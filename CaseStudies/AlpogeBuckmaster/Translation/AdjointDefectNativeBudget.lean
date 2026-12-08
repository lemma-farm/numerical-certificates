import Translation.InstanceDataReductionNativePacked
import Translation.AdjointDefectRowBudgets

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.AdjointDefect Breakdown.CellReduction.Instantiation AdjointDefectEnclosure
noncomputable section

set_option maxHeartbeats 1500000

/-- The scalar caps and both coordinate tables are the exact slots of the
native entries. Matching the surrounding affine and domain views then
identifies the entire scalar residual with the native adjoint-defect row. -/
theorem budget_matches_native
    (s : Reduction.Layout n width c e m) (a : Sources s P) (shells : ℕ)
    (offset : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])
    (w : Tensor P) (reps : Finset (ℤ × ℤ)) (b : BudgetLayout P (parameters s))
    (table : b.scalars = a.adjointDefects) (j : Fin (parameters s)) :
    let d := (decodePacked s a shells offset w reps).cert
    let r := (entries s a shells offset w).adjointDefect j
    b.weight.eval (.cons w .nil) = .cons (fun _ => d.weight) .nil →
    b.rate.eval (.cons w .nil) = .cons (fun u => r.periodRate (u 0)) .nil →
    (b.pinCoef j).eval (.cons w .nil) = .cons (fun u => r.pinCoef (u 0)) .nil →
    b.coordRadius.eval (.cons w .nil) = .cons (fun u => coordRadius d (u 0)) .nil →
    BudgetMatches b w d j r := by
  intro d r weight rate pin radius
  refine ⟨?_, ?_, ?_, rfl, fun _ => rfl, weight, rate, pin, radius⟩
  · intro cap
    rw [table]
    cases cap <;> rfl
  · rw [table]
    rfl
  · rw [table]
    rfl

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
