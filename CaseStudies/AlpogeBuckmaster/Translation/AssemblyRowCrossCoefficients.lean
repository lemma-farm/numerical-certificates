import Translation.AssemblyEliminationFields

namespace AlpogeBuckmaster.Translation.AssemblyRows
open Breakdown.CertCell Assembly Breakdown.CellCert.CellAnalysis
open Breakdown (alternatingSymbol)
open AssemblyElimination (Coeff eval)
noncomputable section

private def collect {I : Type} [Fintype I] (deg : ℕ) (weight : I → ℂ)
    (place : I → Fin (deg + 1) × Fin (deg + 1)) : Coeff deg :=
  fun i j => ∑ u, if (i, j) = place u then weight u else 0

private theorem eval_collect {I : Type} [Fintype I] (box : CellBox) (p : ℝ × ℝ)
    (deg : ℕ) (weight : I → ℂ) (place : I → Fin (deg + 1) × Fin (deg + 1)) :
    eval box (collect deg weight place) p = ∑ u, weight u *
      (box.refR p.1 : ℂ) ^ (place u).1.val * (box.refZ p.2 : ℂ) ^ (place u).2.val := by
  classical
  let monomial (ij : Fin (deg+1) × Fin (deg+1)) :=
    (box.refR p.1 : ℂ) ^ ij.1.val * (box.refZ p.2 : ℂ) ^ ij.2.val
  calc
    _ = ∑ ij : Fin (deg+1) × Fin (deg+1),
        ∑ u, (if ij = place u then weight u * monomial ij else 0) := by
      simp only [eval, collect, Fintype.sum_prod_type, Finset.sum_mul, ite_mul, zero_mul, monomial, mul_assoc]
    _ = _ := by rw [Finset.sum_comm]; simp [monomial, mul_assoc]

/-- Zero extension to the common coefficient degree. -/
def crossPad (p : CellPoly) (h : p.deg ≤ degree) : Coeff degree :=
  collect degree (fun ij : Fin (p.deg+1) × Fin (p.deg+1) => p.coef ij.1 ij.2)
    (fun ij => (ij.1.castLE (by omega), ij.2.castLE (by omega)))

theorem crossPad_eval (box : CellBox) (x : ℝ × ℝ) (p : CellPoly) (h : p.deg ≤ degree) :
    eval box (crossPad p h) x = p.eval box x := by
  rw [crossPad, eval_collect, Fintype.sum_prod_type]
  rfl

private def product (a : Coeff d) (b : Coeff e) : Coeff (d+e) :=
  let l (u : (Fin (d+1) × Fin (d+1)) × (Fin (e+1) × Fin (e+1))) := a u.1.1 u.1.2 * b u.2.1 u.2.2
  let place (u : (Fin (d+1) × Fin (d+1)) × (Fin (e+1) × Fin (e+1))) :
      Fin (d+e+1) × Fin (d+e+1) :=
    (⟨u.1.1.val + u.2.1.val, by have := u.1.1.isLt; have := u.2.1.isLt; omega⟩,
     ⟨u.1.2.val + u.2.2.val, by have := u.1.2.isLt; have := u.2.2.isLt; omega⟩)
  collect (d+e) l place

private theorem eval_product (box : CellBox) (p : ℝ × ℝ) (a : Coeff d) (b : Coeff e) :
    eval box (product a b) p = eval box a p * eval box b p := by
  rw [product, eval_collect]
  simp only [Fintype.sum_prod_type, eval, pow_add]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

private def conjugate (a : Coeff d) : Coeff d := fun i j => starRingEnd ℂ (a i j)

private theorem eval_conjugate (box : CellBox) (p : ℝ × ℝ) (a : Coeff d) :
    eval box (conjugate a) p = starRingEnd ℂ (eval box a p) := by
  simp [eval, conjugate, map_sum]

private theorem eval_sum {I : Type} [Fintype I] (box : CellBox) (c : I → Coeff d) (p : ℝ × ℝ) :
    eval box (∑ i, c i) p = ∑ i, eval box (c i) p := by
  simp only [eval, Finset.sum_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem eval_scale (box : CellBox) (a : ℂ) (c : Coeff d) (p : ℝ × ℝ) :
    eval box (a • c) p = a * eval box c p := by
  simp [eval, Finset.mul_sum, mul_assoc]

/-- Build the nine strain slots and three velocity slots from the test and
model coefficients by the same signed contractions as the paper. -/
def crossCoefficients (velocity vorticity tests : Fin 3 → Coeff degree) (j : Fin 12) : Coeff (degree+degree) :=
  if h : j.val < 9 then
    let a : Fin 3 := ⟨j.val / 3, by omega⟩
    let b : Fin 3 := ⟨j.val % 3, Nat.mod_lt _ (by norm_num)⟩
    conjugate (∑ i : Fin 3, (alternatingSymbol i b a : ℂ) •
      ∑ s : Fin 3, ∑ l : Fin 3, (alternatingSymbol i s l : ℂ) •
        product (velocity s) (conjugate (tests l)))
  else
    let a : Fin 3 := ⟨j.val - 9, by omega⟩
    conjugate (∑ s : Fin 3, ∑ l : Fin 3, (alternatingSymbol a s l : ℂ) •
      product (conjugate (tests s)) (vorticity l))

theorem crossCoefficients_eval (box : CellBox) (p : ℝ × ℝ)
    (velocity vorticity tests : Fin 3 → Coeff degree) (j : Fin 12) :
    eval box (crossCoefficients velocity vorticity tests j) p =
      crossTest (fun a => eval box (velocity a) p) (fun a => eval box (vorticity a) p)
        (fun a => eval box (tests a) p) j := by
  unfold crossCoefficients crossTest pairVec
  split_ifs <;> simp only [eval_conjugate, eval_sum, eval_scale, eval_product, mul_assoc]

end
end AlpogeBuckmaster.Translation.AssemblyRows
