import Translation.CreditEvalCover
import Translation.TreeLeaves

namespace AlpogeBuckmaster.Translation.CreditEval
open NumericalCertificates Breakdown.CertCell Breakdown.CellCert.CellFormula
open CellCalculus
noncomputable section

/-- A native vertical-velocity datum and the coefficients of its physical test. -/
structure PlaneSideSource (L : CellLayout) where
  mode : L.modes
  face : Fin L.segCount
  testIndex : Fin (L.degSide+2)
  coefficients : Fin (testIndex.val+1) → ℝ

def PlaneSideSource.datum (s : PlaneSideSource L) : L.Datum :=
  CellDatum.sideVelocity s.mode s.face 2 s.testIndex

def PlaneSideSource.test (s : PlaneSideSource L) (r : ℝ) : ℝ :=
  ∑ i, s.coefficients i * r^i.val

structure PlaneSideChecks (s : PlaneSideSource L) (S : Bridge.PlaneSegment)
    (j : Fin S.testCount) (x : L.Datum) (n : ℤ) (id : L.Datum ↪ ℤ) : Prop where
  mode : IntegerEqual (s.mode : ℤ) n
  coordinate : IntegerEqual (id x) (id s.datum)
  horizontal : IntegerEqual (if (L.segment s.face).radial then 1 else 0) 0
  ground : RealEqual (L.segment s.face).level 0
  positiveHeight : 0 < (L.segment s.face).other
  lower : RealEqual (L.segment s.face).lo S.lower
  upper : RealEqual (L.segment s.face).hi S.upper
  testRepresentation : S.test j = s.test
  coefficients : ∀ i, RealEqual (s.coefficients i) ((L.segment s.face).testCoef s.testIndex i)

/-- Decode the actual paper datum and identify its test on the whole real line. -/
theorem isPlaneSideDatum_of_checks (s : PlaneSideSource L) (S : Bridge.PlaneSegment)
    (j : Fin S.testCount) (x : L.Datum) (n : ℤ) (id : L.Datum ↪ ℤ)
    (h : PlaneSideChecks s S j x n id) :
    Breakdown.CertCell.CreditEval.IsPlaneSideDatum L S j x n := by
  have horizontal := (integerEqual_iff _ _).1 h.horizontal
  refine ⟨s.mode, s.face, s.testIndex, (integerEqual_iff _ _).1 h.mode,
    id.injective ((integerEqual_iff _ _).1 h.coordinate), ?_, (realEqual_iff _ _).1 h.ground,
    h.positiveHeight, (realEqual_iff _ _).1 h.lower, (realEqual_iff _ _).1 h.upper, ?_⟩
  · intro radial
    simp [radial] at horizontal
  · intro r
    rw [h.testRepresentation, FaceSegment.test, PlaneSideSource.test,
      ← Fin.sum_univ_eq_sum_range (fun i : ℕ => (L.segment s.face).testCoef s.testIndex i * r^i)]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun a : ℝ => a * r^i.val) ((realEqual_iff _ _).1 (h.coefficients i)).symm

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}

abbrev datumLayout (R : CellCalculusEntry D) (j : Fin R.creditCount)
    (d : Fin (R.creditPatch j).dataCount) : CellLayout :=
  (R.layouts (R.creditOwner j d)).layout (R.creditCoord j d).1.1

abbrev patchSegment (R : CellCalculusEntry D) (j : Fin R.creditCount)
    (d : Fin (R.creditPatch j).dataCount) : Bridge.PlaneSegment :=
  (R.creditPatch j).segment ((R.creditPatch j).dataOf d).1

/-- The integer datum ID can be read directly from the row order used by the leaf form. -/
def leafDatumId {T : TreeEntry D R}
    (e : SignedTree.LeafLayout T rows total width nulls) (K : Fin D.mesh.count)
    (ι : D.mesh.resolved K) : ((R.layouts K).layout ι.1).Datum ↪ ℤ where
  toFun x := ((e.cellRow K) (.inl (.inl ⟨ι, x⟩))).val
  inj' := by
    intro x y h
    have same : (Sum.inl (Sum.inl ⟨ι,x⟩) : SignedTree.CellRow R K) = .inl (.inl ⟨ι,y⟩) :=
      (e.cellRow K).injective (Fin.ext (Int.ofNat.inj h))
    simpa using same

structure CreditDatumChecks (R : CellCalculusEntry D) (j : Fin R.creditCount)
    (d : Fin (R.creditPatch j).dataCount) where
  source : PlaneSideSource (datumLayout R j d)
  id : (datumLayout R j d).Datum ↪ ℤ
  harmonic : HarmonicChecks D.azimuthOrder (R.creditCoord j d).1.1 (R.creditPatch j).label
  side : PlaneSideChecks source (patchSegment R j d) ((R.creditPatch j).dataOf d).2
    (R.creditCoord j d).2 (R.creditCoord j d).1.1.1 id

/-- Build the side checks using the cell coordinates that also index the assembled leaf form. -/
def CreditDatumChecks.ofLeafRows {T : TreeEntry D R} (e : SignedTree.LeafLayout T rows total width nulls)
    (j : Fin R.creditCount) (d : Fin (R.creditPatch j).dataCount) (s : PlaneSideSource (datumLayout R j d))
    (harmonic : HarmonicChecks D.azimuthOrder (R.creditCoord j d).1.1 (R.creditPatch j).label)
    (side : PlaneSideChecks s (patchSegment R j d) ((R.creditPatch j).dataOf d).2
      (R.creditCoord j d).2 (R.creditCoord j d).1.1.1 (leafDatumId e (R.creditOwner j d) (R.creditCoord j d).1)) :
    CreditDatumChecks R j d :=
  ⟨s, leafDatumId e (R.creditOwner j d) (R.creditCoord j d).1, harmonic, side⟩

/-- The patch and layout proofs apply to the same `R` and `D` as the checked data IDs and rectangles. -/
theorem creditEvalConditions_of_checks (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)
    (datum : ∀ j d, CreditDatumChecks R j d)
    (covers : ∀ j, ∃ nr nz, ∃ g : PatchCover D.mesh nr nz, g.Checks (R.creditPatch j))
    (patches : ∀ j, Bridge.IsCreditPatch (R.creditPatch j))
    (layouts : ∀ K, IsCellModeLayouts D.azimuthOrder D.mesh K (R.layouts K)) :
    Breakdown.CertCell.CreditEval.CreditEvalConditions D R := by
  refine ⟨?_, ?_, patches, ?_, layouts⟩
  · intro j d
    exact (harmonicChecks_iff _ _ _).1 (datum j d).harmonic
  · intro j d
    exact isPlaneSideDatum_of_checks _ _ _ _ _ _ (datum j d).side
  · intro j
    obtain ⟨_, _, g, checked⟩ := covers j
    exact g.region_in_mesh _ checked

end
end AlpogeBuckmaster.Translation.CreditEval
