import Translation.AssemblyPotentialKept

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open Breakdown Breakdown.CertCell Assembly Breakdown.CellCert.CellFormula Matrix
open AssemblyGamma AssemblyElimination
open MvPolynomial (C)
noncomputable section
variable {I J K V : Type}

def evaluateMatrix (A : Matrix I J Poly) (p : ℝ × ℝ) : Matrix I J ℂ :=
  A.map (atPoint p)

def polynomialAdjoint (A : Matrix I J Poly) : Matrix J I Poly :=
  fun i j => conjugate (A j i)

theorem evaluateMatrix_adjoint (A : Matrix I J Poly) (p : ℝ × ℝ) :
    evaluateMatrix (polynomialAdjoint A) p = (evaluateMatrix A p)ᴴ := by
  ext i j
  simp [evaluateMatrix,polynomialAdjoint,Matrix.conjTranspose_apply,conjugate_at]

theorem evaluateMatrix_mul [Fintype J] (A : Matrix I J Poly) (B : Matrix J K Poly)
    (p : ℝ × ℝ) :
    evaluateMatrix (A * B) p = evaluateMatrix A p * evaluateMatrix B p := by
  ext i j
  simp [evaluateMatrix,Matrix.mul_apply]

theorem evaluateMatrix_add (A B : Matrix I J Poly) (p : ℝ × ℝ) :
    evaluateMatrix (A + B) p = evaluateMatrix A p + evaluateMatrix B p := by
  ext i j
  simp [evaluateMatrix]

def polynomialScale (c : Poly) (A : Matrix I J Poly) : Matrix I J Poly :=
  fun i j => c * A i j

theorem evaluateMatrix_scale (c : Poly) (A : Matrix I J Poly) (p : ℝ × ℝ) :
    evaluateMatrix (polynomialScale c A) p = atPoint p c • evaluateMatrix A p := by
  ext i j
  simp [evaluateMatrix,polynomialScale,smul_eq_mul]

def polynomialSesq [Fintype I] [Fintype J] (A : Matrix I V Poly) (M : Matrix I J Poly)
    (B : Matrix J V Poly) : Matrix V V Poly :=
  polynomialAdjoint A * M * B

theorem polynomialSesq_value [Fintype I] [Fintype J] [Fintype V] (A : Matrix I V Poly)
    (M : Matrix I J Poly) (B : Matrix J V Poly) (x : V → ℂ) (p : ℝ × ℝ) :
    quadFormValue (evaluateMatrix (polynomialSesq A M B) p) x =
      (star (evaluateMatrix A p *ᵥ x) ⬝ᵥ (evaluateMatrix M p *ᵥ (evaluateMatrix B p *ᵥ x))).re := by
  rw [polynomialSesq,evaluateMatrix_mul,evaluateMatrix_mul,evaluateMatrix_adjoint]
  unfold quadFormValue
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]

theorem sesq12_dot (A : Matrix (Fin 12) (Fin 12) ℂ) (u v : Fin 12 → ℂ) :
    sesq12 A u v = star u ⬝ᵥ (A *ᵥ v) := by
  simp only [sesq12,dotProduct,mulVec,Pi.star_apply,Finset.mul_sum]
  simp only [mul_assoc]
  rfl

def polynomialSquare [Fintype I] (A : Matrix I V Poly) : Matrix V V Poly :=
  polynomialAdjoint A * A

private theorem dot_sq [Fintype I] (u : I → ℂ) :
    (star u ⬝ᵥ u).re = cnormSq u := by
  simp [dotProduct,cnormSq,Pi.star_apply,Complex.mul_re,Complex.sq_norm,Complex.normSq_apply]

theorem polynomialSquare_value [Fintype I] [Fintype V] (A : Matrix I V Poly)
    (x : V → ℂ) (p : ℝ × ℝ) :
    quadFormValue (evaluateMatrix (polynomialSquare A) p) x = cnormSq (evaluateMatrix A p *ᵥ x) := by
  rw [polynomialSquare,evaluateMatrix_mul,evaluateMatrix_adjoint]
  unfold quadFormValue
  rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, dot_sq]

theorem polynomialScale_value [Fintype V] (c : Poly) (A : Matrix V V Poly)
    (x : V → ℂ) (p : ℝ × ℝ) (r : ℝ) (value : atPoint p c = (r : ℂ)) :
    quadFormValue (evaluateMatrix (polynomialScale c A) p) x =
      r * quadFormValue (evaluateMatrix A p) x := by
  rw [evaluateMatrix_scale,value,form_real_smul]

end
end AlpogeBuckmaster.Translation.AssemblyPotential
