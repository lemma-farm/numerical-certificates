import Translation.AssemblyPotentialNativeDensityMatrix

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open Breakdown Breakdown.CertCell Assembly Breakdown.CellCert.CellFormula
open Breakdown.CellCert.CellAnalysis Matrix
open AssemblyGamma AssemblyElimination
open MvPolynomial (C)
noncomputable section

def gradientColumns (A : Matrix (Fin 12) V Poly) : Matrix (Fin 3 × Fin 3) V Poly :=
  fun ab => A ⟨3 * ab.1.val + ab.2.val, by omega⟩

def velocityColumns (A : Matrix (Fin 12) V Poly) : Matrix (Fin 3) V Poly :=
  fun i => A ⟨9 + i.val, by omega⟩

private def curlMatrix : Matrix (Fin 3) (Fin 3 × Fin 3) Poly :=
  fun i ab => C (alternatingSymbol i ab.2 ab.1 : ℂ)

def curlColumns (A : Matrix (Fin 12) V Poly) : Matrix (Fin 3) V Poly :=
  curlMatrix * gradientColumns A

theorem gradientColumns_value [Fintype V] (A : Matrix (Fin 12) V Poly) (x : V → ℂ) (p : ℝ × ℝ) :
    evaluateMatrix (gradientColumns A) p *ᵥ x = gradOf (evaluateMatrix A p *ᵥ x) := rfl

theorem velocityColumns_value [Fintype V] (A : Matrix (Fin 12) V Poly) (x : V → ℂ) (p : ℝ × ℝ) :
    evaluateMatrix (velocityColumns A) p *ᵥ x = velOf (evaluateMatrix A p *ᵥ x) := rfl

theorem curlColumns_value [Fintype V] (A : Matrix (Fin 12) V Poly) (x : V → ℂ) (p : ℝ × ℝ) :
    evaluateMatrix (curlColumns A) p *ᵥ x = curlOfGrad (gradOf (evaluateMatrix A p *ᵥ x)) := by
  rw [curlColumns,evaluateMatrix_mul,← mulVec_mulVec,gradientColumns_value]
  funext i
  unfold curlOfGrad mulVec dotProduct
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  simp [evaluateMatrix,curlMatrix,atPoint]

def splitColumns [Fintype V] (c g v : ℝ) (A : Matrix (Fin 12) V Poly) : Matrix V V Poly :=
  polynomialScale (C (c : ℂ)) (polynomialSquare (curlColumns A)) +
    polynomialScale (C (g : ℂ)) (polynomialSquare (gradientColumns A)) +
    polynomialScale (C (v : ℂ)) (polynomialSquare (velocityColumns A))

theorem splitColumns_value [Fintype V] (c g v : ℝ) (A : Matrix (Fin 12) V Poly)
    (x : V → ℂ) (p : ℝ × ℝ) :
    let u := evaluateMatrix A p *ᵥ x
    quadFormValue (evaluateMatrix (splitColumns c g v A) p) x =
      splitCharge c g v (velOf u) (gradOf u) := by
  intro u
  simp only [splitColumns,evaluateMatrix_add,form_add,splitCharge]
  rw [polynomialScale_value _ _ _ _ c (MvPolynomial.eval_C _),
    polynomialScale_value _ _ _ _ g (MvPolynomial.eval_C _),
    polynomialScale_value _ _ _ _ v (MvPolynomial.eval_C _)]
  simp only [polynomialSquare_value,curlColumns_value,gradientColumns_value,velocityColumns_value]
  rfl

theorem velOf_pairVec (g : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℂ) : velOf (pairVec g v) = v := by
  funext i
  fin_cases i <;> rfl

theorem gradOf_pairVec (g : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℂ) : gradOf (pairVec g v) = pairArray g := by
  funext ab
  obtain ⟨i,j⟩ := ab
  fin_cases i <;> fin_cases j <;> rfl

private theorem permSign_alternating (i j l : Fin 3) : CellCert.permSign i j l = alternatingSymbol i j l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> norm_num [CellCert.permSign,alternatingSymbol]

theorem cnormSq_curlOfGrad (g : Fin 3 → Fin 3 → ℂ) :
    cnormSq (curlOfGrad (pairArray g)) = curlSq g := by
  simp [cnormSq,curlOfGrad,curlSq,curlComp,pairArray,permSign_alternating]

theorem cnormSq_pairArray (g : Fin 3 → Fin 3 → ℂ) : cnormSq (pairArray g) = sumSq g := by
  rw [cnormSq,Fintype.sum_prod_type]
  rfl

end
end AlpogeBuckmaster.Translation.AssemblyPotential
