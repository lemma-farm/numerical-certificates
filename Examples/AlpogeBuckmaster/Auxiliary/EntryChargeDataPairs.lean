import Certificate.EntryChargeDataPairs
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.EntryChargeData
open NumericalCertificates RealNode
noncomputable section

def PairSlackChecks (weights : Tensor (Vec count)) (cost : ℝ) : Prop :=
  ∀ ε > 0, allPositive [[count], []]
    ((pairSlackResiduals count).eval (.cons weights (.cons (fun _ => cost) (.cons (fun _ => ε) .nil))))

private theorem pairSlackResiduals_eval (weights : Tensor (Vec count)) (cost ε : ℝ) :
    (pairSlackResiduals count).eval (.cons weights (.cons (fun _ => cost) (.cons (fun _ => ε) .nil))) =
      .cons weights (.cons (fun _ => cost + ε) .nil) := by
  let bound : Tensor R0 := fun _ => ∑ _ : Coord [], ∑ _ : Coord [], (cost + ε)
  change Tuple.cons weights (.cons bound .nil) = _
  have eq : bound = fun _ => cost + ε := by
    funext o
    simp [bound, Coord]
  rw [eq]

theorem pairSlackChecks_iff (weights : Tensor (Vec count)) (cost : ℝ) :
    PairSlackChecks weights cost ↔ (∀ i : Coord [count], 0 < weights i) ∧ 0 ≤ cost := by
  simp only [PairSlackChecks, pairSlackResiduals_eval, allPositive, and_true,
    nonnegative_iff_positive_slack]
  constructor
  · intro checks
    exact ⟨(checks 1 zero_lt_one).1, fun ε hε => (checks ε hε).2 (fun i => Fin.elim0 i)⟩
  · rintro ⟨weightsPos, costNonneg⟩ ε hε
    exact ⟨weightsPos, fun _ => costNonneg ε hε⟩

end
end AlpogeBuckmaster.Translation.EntryChargeData
