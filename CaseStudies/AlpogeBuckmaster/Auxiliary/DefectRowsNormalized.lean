import Certificate.DefectRowsNormalized
import Auxiliary.CreditTestForm

namespace AlpogeBuckmaster.Translation.DefectRows
open NumericalCertificates RealNode Matrix
open CreditPatch (decodeTestForm)
noncomputable section

def generatorCharge (G : Matrix (Fin n) (Fin n) ℝ) (cap : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, |G i j| * cap i * cap j

theorem quadratic_le_generatorCharge (G : Matrix (Fin n) (Fin n) ℝ)
    {z cap : Fin n → ℝ} (hz : ∀ i, |z i| ≤ cap i) :
    z ⬝ᵥ (G *ᵥ z) ≤ generatorCharge G cap := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, generatorCharge]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  calc
    z i * (G i j * z j) ≤ |z i * (G i j * z j)| := le_abs_self _
    _ = |G i j| * |z i| * |z j| := by simp only [abs_mul]; ring
    _ ≤ |G i j| * cap i * cap j :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)) (hz j) (abs_nonneg _)
        (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hz i)))

private theorem inverseCharge_eval (inverse : Tensor (Mat n n)) (cap : Fin n → ℝ)
    (o : Coord []) :
    let env : Tuple Tensor [Mat n n, Vec n] := .cons inverse (.cons (fun u => cap (u 0)) .nil)
    (inverseCharge .here (.next .here)).eval env o = generatorCharge (decodeTestForm inverse) cap := by
  intro env
  change (∑ a : Coord [n,n], ∑ u : Coord [n], ∑ v : Coord [n],
    Real.sqrt ((inverse a)^2) * cap (u 0) * cap (v 0) * gate (a 0) (u 0) * gate (a 1) (v 0)) = _
  simp_rw [sumMatrix, sumVector]
  change (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
    Real.sqrt ((inverse (pairCoord i j))^2) * cap a * cap b * gate i a * gate j b) = _
  simp [generatorCharge, decodeTestForm, frameMatrix, gate_eq, mul_ite, Real.sqrt_sq_eq_abs]

private def scalar (a : ℝ) : Tensor R0 := fun _ => a

def normalizedBudgetArgs (inverse : Tensor (Mat n n)) (cap : Fin n → ℝ) (scale bound ε : ℝ) :
    Tuple Tensor [Mat n n, Vec n, R0, R0, R0] :=
  .cons inverse (.cons (fun o => cap (o 0)) (.cons (scalar scale) (.cons (scalar bound) (.cons (scalar ε) .nil))))

private theorem normalizedBudget_eval (inverse : Tensor (Mat n n)) (cap : Fin n → ℝ)
    (scale bound ε : ℝ) :
    (normalizedBudget n).eval (normalizedBudgetArgs inverse cap scale bound ε) =
      .cons (scalar (bound + ε))
      (.cons (scalar (bound ^ 2 - scale ^ 2 * generatorCharge (decodeTestForm inverse) cap + ε)) .nil) := by
  let env : Tuple Tensor [Mat n n, Vec n] := .cons inverse (.cons (fun u => cap (u 0)) .nil)
  let charge := (inverseCharge .here (.next .here)).eval env
  change Tuple.cons (scalar (∑ _ : Coord [], ∑ _ : Coord [], (bound + ε)))
    (.cons (scalar (∑ u : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
      (bound ^ 2 - scale ^ 2 * charge u + ε))) .nil) = _
  have h (u : Coord []) : charge u = generatorCharge (decodeTestForm inverse) cap :=
    inverseCharge_eval inverse cap u
  simp [Coord, h]

def NormalizedBudgetChecks (inverse : Tensor (Mat n n)) (cap : Fin n → ℝ) (scale bound : ℝ) : Prop :=
  ∀ ε > 0, allPositive [[], []] ((normalizedBudget n).eval (normalizedBudgetArgs inverse cap scale bound ε))

theorem NormalizedBudgetChecks.sound {inverse : Tensor (Mat n n)} {cap : Fin n → ℝ} {scale bound : ℝ}
    (checks : NormalizedBudgetChecks inverse cap scale bound) :
    0 ≤ bound ∧ scale ^ 2 * generatorCharge (decodeTestForm inverse) cap ≤ bound ^ 2 := by
  have margins (ε : ℝ) (hε : 0 < ε) :
      0 < bound + ε ∧ 0 < bound ^ 2 - scale ^ 2 * generatorCharge (decodeTestForm inverse) cap + ε := by
    have h := checks ε hε
    rw [normalizedBudget_eval] at h
    let o : Coord [] := fun i => Fin.elim0 i
    exact ⟨h.1 o, h.2.1 o⟩
  exact ⟨(nonnegative_iff_positive_slack _).mpr (fun ε hε => (margins ε hε).1),
    sub_nonneg.mp ((nonnegative_iff_positive_slack _).mpr (fun ε hε => (margins ε hε).2))⟩

end
end AlpogeBuckmaster.Translation.DefectRows
