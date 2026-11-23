import Translation.CreditEval
import Translation.CreditEnergyChecks
import Translation.CreditPhysicalTests

namespace AlpogeBuckmaster.Translation.CreditPatch
open NumericalCertificates RealNode Breakdown.CertCell
open ComplexNode (CMat)
noncomputable section

/-- The finite geometry, physical test polynomials, and matrices of one planar patch. -/
structure PlanarTables (P : Bridge.CreditPatch) (dr dz : Nat) where
  knots : Tensor (Vec (P.segmentCount+1))
  height : ℝ
  charge : ℝ
  tests : Tensor (PhysicalTestCoefficients P.testCount dr dz)
  side : ∀ s, Tensor (Mat (P.segment s).testCount (dr+3+1))
  form : Tensor (Mat P.testCount P.testCount)
  inverse : Tensor (Mat P.testCount P.testCount)
  trace : Tensor (Mat P.testCount P.dataCount)

def PlanarTables.geometryPatch {P : Bridge.CreditPatch} (d : PlanarTables P dr dz) : Bridge.CreditPatch :=
  withGeometry (withSegmentTestTables P (dr+3+1) d.side) d.knots d.height d.charge

def PlanarTables.decode {P : Bridge.CreditPatch} (d : PlanarTables P dr dz)
    (credit : Tensor (CMat P.dataCount P.dataCount)) : Bridge.CreditPatch :=
  withAlgebraTables (withPhysicalTests d.geometryPatch d.tests) d.form d.trace credit

/-- All tests on the decoded patch use the same trace, energy, and credit matrices. -/
structure PlanarChecks {P : Bridge.CreditPatch} (d : PlanarTables P dr dz)
    (credit : Tensor (CMat P.dataCount P.dataCount)) : Prop where
  geometry : GeometryChecks d.knots d.height d.charge
  form : TestFormChecks d.form d.inverse
  energy : EnergyChecks (d.decode credit) d.form
  dominance : DominanceChecks d.inverse d.trace credit
  trace : TraceChecks (withPhysicalTests d.geometryPatch d.tests) d.trace
    (fun _ => physicalBottomCoefficients d.geometryPatch d.tests) (segmentTraceTable P (dr+3+1) d.side)

/-- All fields of `IsCreditPatch` refer to the same decoded physical patch. -/
theorem PlanarTables.isCreditPatch {P : Bridge.CreditPatch} (d : PlanarTables P dr dz)
    (credit : Tensor (CMat P.dataCount P.dataCount)) (checks : PlanarChecks d credit) :
    Bridge.IsCreditPatch (d.decode credit) := by
  let Q := d.decode credit
  let base := d.geometryPatch
  have g : GeometryFacts base :=
    geometry_of_checks (withSegmentTestTables P (dr+3+1) d.side) d.knots checks.geometry
      (segmentTests_continuous P (dr+3+1) d.side)
  obtain ⟨lip, sides, top⟩ := physicalTests_geometry base d.tests g.inner_lt_outer g.height_pos
  have sideAt : ∀ d' r, (base.segment (base.dataOf d').1).lower ≤ r →
      r ≤ (base.segment (base.dataOf d').1).upper →
      (base.segment (base.dataOf d').1).test (base.dataOf d').2 r =
        evalRow (segmentTraceTable P (dr+3+1) d.side) d' r :=
    fun d' r _ _ => segmentTraceTable_eval P (dr+3+1) d.side d' r
  have algebra := algebraAndTrace_of_checks (withPhysicalTests base d.tests) d.form d.inverse d.trace credit
    (fun _ => physicalBottomCoefficients base d.tests) (segmentTraceTable P (dr+3+1) d.side)
    (physicalTests_bottom_on_segments base d.tests g.inner_lt_outer g.segments_inside) sideAt
    checks.form checks.dominance checks.trace
  refine ⟨g.inner_pos, g.inner_lt_outer, g.height_pos, g.charge_measurable, g.charge_lower_pos,
    g.charge_between, lip, sides, top, g.segments, g.segments_cover, g.segments_disjoint,
    g.segments_inside, algebra.2.2, algebra.1, ?_, algebra.2.1⟩
  intro c
  exact (energy_le Q c g.inner_pos g.inner_lt_outer.le g.height_pos.le g.charge_lower_pos
    (fun p => (g.charge_between p).1) g.charge_measurable lip top).2.trans
    (spectral_of_checks Q d.form rfl checks.energy c)

theorem PlanarTables.credit_at_of_eq {P : Bridge.CreditPatch} (d : PlanarTables P dr dz)
    (credit : Tensor (CMat P.dataCount P.dataCount)) (same : d.decode credit = P)
    (i j : Fin P.dataCount) : credit (pairCoord i j) = P.credit i j := by
  have packed := congrArg (fun p : Bridge.CreditPatch =>
    (⟨p.dataCount, p.credit⟩ : Σ n, Matrix (Fin n) (Fin n) ℂ)) same
  have matrix : (d.decode credit).credit = P.credit := eq_of_heq (Sigma.mk.inj packed).2
  exact congrFun (congrFun matrix i) j

variable {D : CellLayerData k C nE nM}

/-- Install the physical patch decoders in the common cell-calculus entry. -/
def withPlanarCredit (R : CellCalculus.CellCalculusEntry D) {dr dz : Fin R.creditCount → Nat}
    (tables : ∀ j, PlanarTables (R.creditPatch j) (dr j) (dz j))
    (credit : ∀ j, Tensor (CMat (R.creditPatch j).dataCount (R.creditPatch j).dataCount)) :
    CellCalculus.CellCalculusEntry D :=
  { R with creditPatch := fun j => (tables j).decode (credit j) }

theorem withPlanarCredit_credit_at (R : CellCalculus.CellCalculusEntry D) {dr dz : Fin R.creditCount → Nat}
    (tables : ∀ j, PlanarTables (R.creditPatch j) (dr j) (dz j))
    (credit : ∀ j, Tensor (CMat (R.creditPatch j).dataCount (R.creditPatch j).dataCount))
    (j : Fin R.creditCount) (a b : Fin (R.creditPatch j).dataCount) :
    ((withPlanarCredit R tables credit).creditPatch j).credit a b = credit j (pairCoord a b) := rfl

open AlpogeBuckmaster.Translation.CreditEval (CreditDatumChecks PatchCover creditEvalConditions_of_checks) in
/-- Verify patch coverage and native trace datums against the same decoded cell entry. -/
theorem withPlanarCredit_creditEval (R : CellCalculus.CellCalculusEntry D) {dr dz : Fin R.creditCount → Nat}
    (tables : ∀ j, PlanarTables (R.creditPatch j) (dr j) (dz j))
    (credit : ∀ j, Tensor (CMat (R.creditPatch j).dataCount (R.creditPatch j).dataCount))
    (checks : ∀ j, PlanarChecks (tables j) (credit j)) :
    let Q := withPlanarCredit R tables credit
    (∀ j d, CreditDatumChecks Q j d) →
    (∀ j, ∃ nr nz, ∃ g : PatchCover D.mesh nr nz, g.Checks (Q.creditPatch j)) →
    (∀ K, CellCalculus.IsCellModeLayouts D.azimuthOrder D.mesh K (Q.layouts K)) →
    Breakdown.CertCell.CreditEval.CreditEvalConditions D Q := by
  intro Q datum covers layouts
  exact creditEvalConditions_of_checks D Q datum covers
    (fun j => (tables j).isCreditPatch (credit j) (checks j)) layouts

end
end AlpogeBuckmaster.Translation.CreditPatch

namespace AlpogeBuckmaster.Translation.SignedTree
open NumericalCertificates RealNode Breakdown.CertCell
open AlpogeBuckmaster.Translation.CreditEval (CreditDatumChecks PatchCover creditEvalConditions_of_checks)
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
variable {rows : Fin D.mesh.count → Nat} {total width nulls : Nat}

/-- The planar patches are checked on the actual cell mesh using the credit
matrices in the same tables that assemble the signed tree's leaves. -/
theorem LeafTables.creditEval_of_planarChecks (d : LeafTables R rows total width nulls)
    (planar : ∀ j, ∃ dr dz, ∃ tables : CreditPatch.PlanarTables (R.creditPatch j) dr dz,
      tables.decode (d.credit j) = R.creditPatch j ∧ CreditPatch.PlanarChecks tables (d.credit j))
    (datum : ∀ j r, CreditDatumChecks R j r)
    (covers : ∀ j, ∃ nr nz, ∃ g : PatchCover D.mesh nr nz, g.Checks (R.creditPatch j))
    (layouts : ∀ K, CellCalculus.IsCellModeLayouts D.azimuthOrder D.mesh K (R.layouts K)) :
    Breakdown.CertCell.CreditEval.CreditEvalConditions D R ∧
      ∀ j a b, d.credit j (pairCoord a b) = (R.creditPatch j).credit a b := by
  constructor
  · apply creditEvalConditions_of_checks D R datum covers _ layouts
    intro j
    obtain ⟨dr,dz,tables,same,checks⟩ := planar j
    exact same ▸ tables.isCreditPatch (d.credit j) checks
  · intro j a b
    obtain ⟨dr,dz,tables,same,checks⟩ := planar j
    exact tables.credit_at_of_eq (d.credit j) same a b

end
end AlpogeBuckmaster.Translation.SignedTree
