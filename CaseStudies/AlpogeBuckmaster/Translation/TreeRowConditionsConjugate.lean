import Translation.CellCalculusLayoutGeometry
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.TreeRowConditions
open Breakdown.CertCell Assembly
open Breakdown.CellCert.CellFormula (CellLayout)
open CellCalculusLayout (modeLayout)
noncomputable section

/-- The geometric data attached to an index come from the common cell,
independently of the harmonic's mode and degree. -/
structure ConjugateGeometry (L L' : CellLayout) : Prop where
  box : L.box = L'.box
  bases : L.bases = L'.bases
  segment : ∀ i j, i.val = j.val → L.segment i = L'.segment j
  pressure : ∀ i j, i.val = j.val → L.presSegment i = L'.presSegment j
  corner : ∀ i j, i.val = j.val → L.corner i = L'.corner j
  cornerOther : ∀ i j, i.val = j.val → L.cornerOther i = L'.cornerOther j

theorem conjugateGeometry_of_layouts (M : CellMesh) (m : ℕ) (K : Fin M.count) (axis : Bool)
    (bases : Breakdown.CellCert.CellAnalysis.CellBases)
    (testCoef : ℝ → ℝ → ℕ → ℕ → ℝ) (ι ι' : ℤ × ℤ) :
    ConjugateGeometry (modeLayout M m K axis bases testCoef ι) (modeLayout M m K axis bases testCoef ι') := by
  refine ⟨rfl,rfl,?_,?_,?_,?_⟩
  all_goals
    intro i j h
    have same : i = j := Fin.ext h
    cases same
    rfl

/-- Check a conjugated datum's tag, reversed mode, and finite indices. -/
def ConjugateIndices (L L' : CellLayout) : L.Datum → L'.Datum → Prop
  | .inl i, .inl j =>
    (j.1 : ℤ) = -(i.1 : ℤ) ∧ i.2.1 = j.2.1 ∧ i.2.2.1 = j.2.2.1 ∧
      i.2.2.2.1.val = j.2.2.2.1.val ∧ i.2.2.2.2.val = j.2.2.2.2.val
  | .inr (.inl i), .inr (.inl j) =>
    (j.1 : ℤ) = -(i.1 : ℤ) ∧ i.2.1 = j.2.1 ∧ i.2.2.1.val = j.2.2.1.val ∧ i.2.2.2.val = j.2.2.2.val
  | .inr (.inr (.inl i)), .inr (.inr (.inl j)) =>
    (j.1 : ℤ) = -(i.1 : ℤ) ∧ i.2.1.val = j.2.1.val ∧ i.2.2.1 = j.2.2.1 ∧ i.2.2.2.val = j.2.2.2.val
  | .inr (.inr (.inr (.inl i))), .inr (.inr (.inr (.inl j))) =>
    (j.1 : ℤ) = -(i.1 : ℤ) ∧ i.2.1.val = j.2.1.val ∧ i.2.2.1 = j.2.2.1 ∧ i.2.2.2.val = j.2.2.2.val
  | .inr (.inr (.inr (.inr (.inl i)))), .inr (.inr (.inr (.inr (.inl j)))) =>
    (j.1 : ℤ) = -(i.1 : ℤ) ∧ i.2.1.val = j.2.1.val ∧ i.2.2.val = j.2.2.val
  | .inr (.inr (.inr (.inr (.inr (.inl i))))), .inr (.inr (.inr (.inr (.inr (.inl j))))) =>
    (j.1 : ℤ) = -(i.1 : ℤ) ∧ i.2.1.val = j.2.1.val ∧ i.2.2 = j.2.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))), .inr (.inr (.inr (.inr (.inr (.inr (.inl j)))))) =>
    i.val = j.val
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))), .inr (.inr (.inr (.inr (.inr (.inr (.inr j)))))) =>
    (j.1 : ℤ) = -(i.1 : ℤ) ∧ i.2.1 = j.2.1 ∧ i.2.2.1 = j.2.2.1 ∧ i.2.2.2.val = j.2.2.2.val
  | _, _ => False

set_option maxHeartbeats 450000 in
theorem conjDatum_of_indices {L L' : CellLayout} (g : ConjugateGeometry L L')
    {i : L.Datum} {j : L'.Datum} (check : ConjugateIndices L L' i j) : ConjDatum L L' i j := by
  rcases i with i|i|i|i|i|i|i|i <;> rcases j with j|j|j|j|j|j|j|j
  all_goals try exact False.elim check
  · exact ⟨g.box,g.bases,check.1,check.2⟩
  · exact ⟨g.box,g.bases,check.1,check.2⟩
  · exact ⟨check.1,g.segment _ _ check.2.1,check.2.2⟩
  · exact ⟨check.1,g.segment _ _ check.2.1,check.2.2⟩
  · exact ⟨check.1,g.pressure _ _ check.2.1,check.2.2⟩
  · exact ⟨check.1,g.corner _ _ check.2.1,g.cornerOther _ _ check.2.1,check.2.2⟩
  · exact ⟨g.corner _ _ check,g.cornerOther _ _ check⟩
  · exact ⟨g.box,g.bases,check.1,check.2⟩

end
end AlpogeBuckmaster.Translation.TreeRowConditions
