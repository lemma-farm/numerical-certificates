import Auxiliary.CellRows
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace AlpogeBuckmaster.Translation.CellRows
open NumericalCertificates ComplexNode Matrix
open scoped ComplexOrder
noncomputable section

private def gateR (i j : ℕ) : ℝ := ((if (i : ℤ)-j=0 then 1 else 0 : ℤ) : ℝ)

private theorem gateR_fin (i j : Fin n) : gateR i.val j.val = if i = j then 1 else 0 := by
  by_cases h : i=j <;> simp [gateR,h,sub_eq_zero,show i.val = j.val ↔ i=j from Fin.ext_iff.symm]

def vectorSquare (v : Fin n → ℂ) := ∑ i, Complex.normSq (v i)

/-- The real scalar margin the row certificate tests on every complex vector. -/
theorem gramMargin_eval (g : Tensor (CMat n n)) (v : Tensor (CVec n)) (o : Coord []) :
    let A : Matrix (Fin n) (Fin n) ℂ := fun i j => g (pairCoord i j)
    let x := fun i => v (vecCoord i)
    ((gramMargin n).eval (.cons g (.cons v .nil))).get .here o =
      (star x ⬝ᵥ A *ᵥ x).re + |1-vectorSquare x| := by
  intro A x
  let f := ∑ u : Coord [n], ∑ m : Coord [n,n], ∑ w : Coord [n],
    (star (v u) * g m * v w).re * gateR (u 0).val (m 0).val * gateR (m 1).val (w 0).val
  let sq := ∑ u : Coord [n], ((v u).re ^ 2 + (v u).im ^ 2)
  change (∑ _ : Coord [], ∑ _ : Coord [], (f + Real.sqrt ((1-sq)^2))) = _
  have form : f = (star x ⬝ᵥ A *ᵥ x).re := by
    unfold f
    simp_rw [sumVector,sumMatrix]
    change (∑ i : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ j : Fin n,
      (star (x i) * A p q * x j).re * gateR i.val p.val * gateR q.val j.val) = _
    simp [gateR_fin,mul_ite,Finset.sum_ite_irrel,dotProduct,mulVec,Finset.mul_sum,mul_assoc]
  have square : sq = vectorSquare x := by
    unfold sq vectorSquare
    rw [sumVector]
    simp [Complex.normSq_apply,x,pow_two]
  simp [Coord,form,square,Real.sqrt_sq_eq_abs]

/-- The extra absolute value in the margin vanishes on each unit vector.
Scaling every nonzero vector to the unit sphere recovers positive definiteness. -/
theorem posDef_of_gramMargin (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (margin : ∀ x : Fin n → ℂ, 0 < (star x ⬝ᵥ A *ᵥ x).re + |1-vectorSquare x|) : A.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hA
  intro x hx
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  have hpos : 0 < vectorSquare x := lt_of_lt_of_le (Complex.normSq_pos.mpr hi)
    (Finset.single_le_sum (f := fun j => Complex.normSq (x j)) (fun _ _ => Complex.normSq_nonneg _)
      (Finset.mem_univ i))
  let a := (Real.sqrt (vectorSquare x))⁻¹
  have hs : Real.sqrt (vectorSquare x) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have unit : a*a*vectorSquare x = 1 := by
    unfold a
    conv_lhs => arg 2; rw [← Real.mul_self_sqrt hpos.le]
    field_simp
  let y := (a : ℂ) • x
  have hy : vectorSquare y = 1 := by
    simpa only [vectorSquare,y,Pi.smul_apply,smul_eq_mul,Complex.normSq_mul,
      Complex.normSq_ofReal,← Finset.mul_sum] using unit
  have pos := margin y
  rw [hy,sub_self,abs_zero,add_zero] at pos
  have scale : (star y ⬝ᵥ A *ᵥ y).re = a * (a * (star x ⬝ᵥ A *ᵥ x).re) := by
    simp [y,star_smul,mulVec_smul,smul_dotProduct,dotProduct_smul]
  rw [scale] at pos
  have im := congrArg Complex.im (hA.star_dotProduct_mulVec_comm x x)
  rw [Complex.lt_def]
  change 0 < _ ∧ 0 = _
  constructor
  · by_contra! hn
    have h := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hn
    nlinarith
  · change -(star x ⬝ᵥ A *ᵥ x).im = _ at im
    linarith

end
end AlpogeBuckmaster.Translation.CellRows
