import Auxiliary.TreeRowReasonSplit
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.TreeRowReason
open Breakdown.CertCell Assembly
open Breakdown.CellCert.CellCoordinates (SkeletonKey)
noncomputable section

inductive EvaluationChoice where
  | direct
  | conjugate
  | reflected
  | reflectedConjugate

/-- The four allowed choices give the label, conjugation, and parity sign. -/
def EvaluationChoice.decode (ι : ℤ × ℤ) (key : SkeletonKey) : EvaluationChoice → KeyEvaluation
  | .direct => ⟨ι,false,1⟩
  | .conjugate => ⟨-ι,true,1⟩
  | .reflected => ⟨labelFlip ι,false,keyFlipSign key⟩
  | .reflectedConjugate => ⟨-labelFlip ι,true,keyFlipSign key⟩

private def horizontalLevel (radial : Bool) (level : ℝ) : Option ℝ :=
  if radial then none else some level

def planeLevel : SkeletonKey → Option ℝ
  | .velocity _ rad lev .. => horizontalLevel rad lev
  | .gradient _ rad lev .. => horizontalLevel rad lev
  | .pressure _ rad lev .. => horizontalLevel rad lev
  | .corner _ p _ => some p.2
  | .stream p => some p.2
  | .private_ => none

private theorem horizontalLevel_zero (radial : Bool) (level : ℝ) :
    horizontalLevel radial level = some 0 ↔ radial = false ∧ level = 0 := by
  cases radial <;> simp [horizontalLevel]

theorem planeLevel_zero (key : SkeletonKey) : planeLevel key = some 0 ↔ keyOnPlane key := by
  cases key <;> simp [planeLevel, keyOnPlane, horizontalLevel_zero]

def PlaneChecks (key : SkeletonKey) : Prop := ∃ z, planeLevel key = some z ∧ TileJoinChecks z 0

theorem PlaneChecks.onPlane {key : SkeletonKey} (checks : PlaneChecks key) : keyOnPlane key := by
  obtain ⟨z, hz, same⟩ := checks
  exact (planeLevel_zero key).1 (hz.trans (congrArg some same.equal))

/-- Compare the decoded choice with the selected evaluation on the actual key. -/
structure EvaluationChecks (choice : EvaluationChoice) (ι : ℤ × ℤ) (key : SkeletonKey)
    (rd : KeyEvaluation) : Prop where
  label : decide (rd.label = (choice.decode ι key).label) = true
  conjugate : decide (rd.conj = (choice.decode ι key).conj) = true
  sign : TileJoinChecks rd.sign (choice.decode ι key).sign
  plane : match choice with
    | .direct | .conjugate => True
    | .reflected | .reflectedConjugate => PlaneChecks key

theorem EvaluationChecks.isKeyEvaluation {choice : EvaluationChoice} {ι : ℤ × ℤ} {key : SkeletonKey}
    {rd : KeyEvaluation} (checks : EvaluationChecks choice ι key rd) : IsKeyEvaluation ι key rd := by
  have label := of_decide_eq_true checks.label
  have conj := of_decide_eq_true checks.conjugate
  have sign := checks.sign.equal
  cases choice with
  | direct => exact Or.inl ⟨label, conj, sign⟩
  | conjugate => exact Or.inr (Or.inl ⟨label, conj, sign⟩)
  | reflected => exact Or.inr (Or.inr (Or.inl ⟨label, conj, PlaneChecks.onPlane checks.plane, sign⟩))
  | reflectedConjugate => exact Or.inr (Or.inr (Or.inr ⟨label, conj, PlaneChecks.onPlane checks.plane, sign⟩))

theorem EvaluationChecks.directOrConjugate {ι : ℤ × ℤ} {key : SkeletonKey}
    {rd : KeyEvaluation}
    (checks : EvaluationChecks (if rd.conj then .conjugate else .direct) ι key rd) :
    rd.sign = 1 ∧
      ((rd.label = ι ∧ rd.conj = false) ∨ (rd.label = -ι ∧ rd.conj = true)) := by
  cases h : rd.conj with
  | false =>
    rw [h] at checks
    exact ⟨checks.sign.equal, Or.inl ⟨of_decide_eq_true checks.label, rfl⟩⟩
  | true =>
    rw [h] at checks
    exact ⟨checks.sign.equal, Or.inr ⟨of_decide_eq_true checks.label, rfl⟩⟩

def normalKeyFlag : SkeletonKey → Bool
  | .velocity n r _ _ _ _ a _ => decide (n = 0 ∧ a = (if r then 0 else 2))
  | _ => false

theorem normalKeyFlag_iff (key : SkeletonKey) : normalKeyFlag key = true ↔ keyVelNormal key := by
  cases key <;> simp [normalKeyFlag, keyVelNormal]

end
end AlpogeBuckmaster.Translation.TreeRowReason
