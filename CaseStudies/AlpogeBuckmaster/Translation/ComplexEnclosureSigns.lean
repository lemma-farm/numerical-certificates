import Auxiliary.ComplexEnclosureSigns
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.ComplexNode
open NumericalCertificates RealNode Matrix
noncomputable section
variable {n pos neg : ℕ}

private theorem positive_at {ss : List Shape} {s : Shape}
    {out : Tuple Tensor (ss.map fun t => ⟨.real, t⟩)} (h : allPositive ss out)
    (r : Slot (ss.map fun t => (⟨.real,t⟩ : TensorTy)) ⟨.real,s⟩) (u : Coord s) : 0 < out.get r u := by
  induction ss generalizing s with
  | nil => cases r
  | cons t ts ih =>
    cases out with | cons a out =>
    cases r with
    | here => exact h.1 u
    | next r => exact ih h.2 r u

private theorem eq_of_norm_margin {R : Type*} [NormedAddCommGroup R] (a b : R)
    (h : ∀ ε : ℝ, 0 < ε → 0 < ε - ‖a - b‖) : a = b := by
  by_contra unequal
  have test := h ‖a - b‖ (norm_pos_iff.mpr (sub_ne_zero.mpr unequal))
  simp at test

attribute [local irreducible] errorChecks

/-- The checked real error tables give the two signs and symmetries on the paper indices. -/
theorem errorFields_of_checks (row : I ≃ Fin n) (rawE rawF : Tensor (Mat n n))
    (E F : Matrix I I ℝ)
    (hE : ∀ i j, rawE (pairCoord (row i) (row j)) = E i j)
    (hF : ∀ i j, rawF (pairCoord (row i) (row j)) = F i j)
    (checks : ErrorChecks rawE rawF) :
    (∀ i j, 0 ≤ E i j) ∧ Eᵀ = E ∧ (∀ i j, 0 ≤ F i j) ∧ Fᵀ = F := by
  have check (ε : ℝ) (hε : 0 < ε)
      (r : Slot [Mat n n, Mat n n, Mat n n, Mat n n] (Mat n n)) (i j : I) :=
    positive_at (checks ε hε) r (pairCoord (row i) (row j))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    apply (nonnegative_iff_positive_slack _).2
    intro ε hε
    have h := check ε hε .here i j
    rwa [inputError_nonneg_eval, hE, add_comm ε] at h
  · ext i j
    apply eq_of_norm_margin
    intro ε hε
    have h := check ε hε (.next .here) j i
    rwa [inputError_symm_eval, hE, hE, ← Real.norm_eq_abs] at h
  · intro i j
    apply (nonnegative_iff_positive_slack _).2
    intro ε hε
    have h := check ε hε (.next (.next .here)) i j
    rwa [frontError_nonneg_eval, hF, add_comm ε] at h
  · ext i j
    apply eq_of_norm_margin
    intro ε hε
    have h := check ε hε (.next (.next (.next .here))) j i
    rwa [frontError_symm_eval, hF, hF, ← Real.norm_eq_abs] at h

attribute [local irreducible] RowsTables.eval

/-- Positive row outputs enforce Hermitian input and base matrices and strictly positive weights. -/
theorem rowSigns_of_checks (row : I ≃ Fin n) (d : RowsTables n pos neg)
    (input base : Matrix I I ℂ) (weight : I → ℝ)
    (hinput : ∀ i j, d.input (pairCoord (row i) (row j)) = input i j)
    (hbase : ∀ i j, d.base (pairCoord (row i) (row j)) = base i j)
    (hweight : ∀ i, d.weight (vecCoord (row i)) = weight i)
    (checks : ∀ ε : ℝ, 0 < ε → allPositive [[n],[n,n],[n,n],[n]] (d.eval ε)) :
    inputᴴ = input ∧ baseᴴ = base ∧ ∀ i, 0 < weight i := by
  refine ⟨?_, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    change star (input j i) = input i j
    apply Eq.symm
    apply eq_of_norm_margin
    intro ε hε
    have h := positive_at (checks ε hε) (.next .here) (pairCoord (row i) (row j))
    rwa [inputHermitian_eval, hinput, hinput] at h
  · apply Matrix.ext
    intro i j
    change star (base j i) = base i j
    apply Eq.symm
    apply eq_of_norm_margin
    intro ε hε
    have h := positive_at (checks ε hε) (.next (.next .here)) (pairCoord (row i) (row j))
    rwa [baseHermitian_eval, hbase, hbase] at h
  · intro i
    have h := positive_at (checks 1 zero_lt_one) .here (vecCoord (row i))
    rwa [rowsWeight_eval, hweight] at h

end
end AlpogeBuckmaster.Translation.ComplexNode
