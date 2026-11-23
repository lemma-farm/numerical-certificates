import Translation.ReductionAdjoint
import Translation.AdjointDefectEnclosure

namespace AlpogeBuckmaster.Translation.ReductionAdjointDefect

open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation Breakdown.CellLayerSystem Breakdown.AdjointDefect
open ReductionAdjoint (Layout Data parameters decodedData)
open private knot_geometry from Auxiliary.AdjointEnclosureRows

noncomputable section

set_option maxHeartbeats 1200000

/-- Read the nonzero scales from the shift block that supplied the parameter
domain of the final reduction data. -/
theorem scales_ne_zero (s : Layout n) (w : (ReductionAdjoint.certificate s).witness)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) (i : Fin (parameters s)) :
    (decodedData s w.val reps D count B).cert.scale i ≠ 0 := by
  let v := ReductionAdjoint.baseWitness s w
  let p := FrozenEnclosureCandidate.potentialWitness s.base v
  let t := FrozenEnclosureCandidate.shiftLayout s.base.base
  let shift := FrozenEnclosureCandidate.shiftWitness s.base p
  have checked := (ShiftEnclosure.parameter_signs t shift).2 i
  change ShiftEnclosure.packedEntry (InstantiationCandidate.shiftTable s.base.base
    (ReductionCandidate.core s.base.base (ReductionAdjoint.reductionData s w.val)))
    (ShiftEnclosure.offScale t) i.val ≠ 0
  exact checked

abbrev shells (s : Layout n) := (FrozenEnclosureCandidate.shiftLayout s.base.base).shells

/-- Use the same radial knots as the adjoint-size checks on the packed
reduction witness. -/
def knots (s : Layout n) (w : Tensor (Data s)) : Tensor (Vec (shells s+2)) :=
  AdjointEnclosure.knotData (ReductionAdjoint.enclosure s) (ReductionAdjoint.enclosureData s w)

theorem knots_geometry (s : Layout n) (w : (ReductionAdjoint.certificate s).witness) :
    let a := vectorEntry (knots s w.val)
    a 0 = 0 ∧ ∀ i < shells s + 1, a i < a (i+1) :=
  knot_geometry (ReductionAdjoint.enclosure s) (ReductionAdjoint.enclosureWitness s w)

/-- Use the exact coordinate radii of the same decoded parameter domain that
the offset tests use. The row budgets below are tested after this update. -/
def withCoordinates (s : Layout n) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) : ReductionEntries (parameters s) :=
  let d := decodedData s w reps D count B
  {B with adjointDefect := fun j => {B.adjointDefect j with coordBound := coordRadius d.cert}}

theorem decoded_coordinates (s : Layout n) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) (j i : Fin (parameters s)) :
    let d := decodedData s w reps D count (withCoordinates s w reps D count B)
    let b := ReductionAdjoint.reduction s w (withCoordinates s w reps D count B)
    (b.adjointDefect j).coordBound i = coordRadius d.cert i := rfl

/-- Enclosure checks evaluated on the coordinate-normalized reduction entries
give the adjoint defect predicate on every active row. -/
theorem checks_of_witness
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (s : Layout n) (w : (ReductionAdjoint.certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n)
    (X : Instance.InstanceData (parameters s) C nE nM) (N : CoerciveNumbers)
    (B : ReductionEntries (parameters s)) :
    let B' := withCoordinates s w.val reps D count B
    let d := decodedData s w.val reps D count B'
    let b := ReductionAdjoint.reduction s w.val B'
    (∀ j ∈ d.cert.adjointSet, AdjointDefectEnclosure.RowChecks w.val m d.cert j (b.adjointDefect j)) →
    ReductionAdjoint.Checks d (ReductionAdjoint.instanceData s w.val X) (ReductionAdjoint.numbers s w.val N) b ∧
      ∀ j ∈ d.cert.adjointSet, AdjointDefectBounded d.cert j (b.adjointDefect j) := by
  intro B' d b h
  have base := ReductionAdjoint.checks_of_witness regularity agree s w reps D count X N B'
  refine ⟨base, AdjointDefectEnclosure.adjoint_defects base.base.adjoint_links h ?_ ?_⟩
  · intro i _
    exact scales_ne_zero s w reps D count B' i
  · intro j _ i
    exact (decoded_coordinates s w.val reps D count B j i).ge

end
end AlpogeBuckmaster.Translation.ReductionAdjointDefect
