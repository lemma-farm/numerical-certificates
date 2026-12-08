import Certificate.PairSurrogatePolynomial
import Translation.PairSurrogateProgram
import Translation.PairSurrogateBudget
import Auxiliary.ComplexCoordinates
import Auxiliary.EnergyLeafLowSlots

namespace AlpogeBuckmaster.Translation.PairSurrogate

open NumericalCertificates TensorMap RealNode ComplexNode FourierReference
open ComplexNode.CoordinateEvaluation AssemblyGamma Breakdown.CertCell
open WeightEnclosure (flattenGrad)
open private profileCoord from Translation.AssemblyGammaProfiles
open private sum_cons from Auxiliary.EnergyLeafLowSlots
open private allowance from Certificate.PairSurrogatePolynomial
noncomputable section

def coefficientCoord (i : Fin n) (a b : Fin (d+1)) : Coord [n,d+1,d+1] :=
  Fin.cases i (Fin.cases a (Fin.cases b (fun k => Fin.elim0 k)))

def polyTensorAt (q : Tensor (PolynomialCoefficients n d)) (p : ℝ × ℝ) (i : Fin n) : ℂ :=
  atPoint p (physical (d := d) (fun a b => q (coefficientCoord i a b)))

theorem evaluatePolynomials_eval (q : Tensor (PolynomialCoefficients n d)) (p : ℝ × ℝ) :
    (evaluatePolynomials n d).eval (.cons q (.cons (fun _ => p.1) (.cons (fun _ => p.2) .nil))) =
      .cons (fun o => polyTensorAt q p (o 0)) .nil := by
  apply congrArg (fun out : Tensor (CVec n) => Tuple.cons out .nil)
  funext o
  let i : Fin n := o 0
  change (∑ u : Coord [n,d+1,d+1], ∑ _ : Coord [], ∑ _ : Coord [],
    q u * (p.1 : ℂ)^((u 1).val : ℤ).toNat * (p.2 : ℂ)^((u 2).val : ℤ).toNat *
      (((gate i (u 0) : ℤ) : ℝ) : ℂ)) = polyTensorAt q p i
  simp_rw [sum_scalar, Int.toNat_natCast, Complex.ofReal_intCast, sum_cons (a := n), sumMatrix]
  change (∑ j : Fin n, ∑ a : Fin (d+1), ∑ b : Fin (d+1),
    q (coefficientCoord j a b) * (p.1 : ℂ)^a.val * (p.2 : ℂ)^b.val * (gate i j : ℂ)) = _
  calc
    _ = ∑ j : Fin n, (∑ a : Fin (d+1), ∑ b : Fin (d+1),
        q (coefficientCoord j a b) * (p.1 : ℂ)^a.val * (p.2 : ℂ)^b.val) * (gate i j : ℂ) := by
      simp only [Finset.sum_mul]
    _ = _ := by rw [sum_gate, polyTensorAt, physical_at]

def polynomialArguments (A : Tensor (PolynomialCoefficients 9 d))
    (E : Tensor (PolynomialCoefficients 1 e)) (p : ℝ × ℝ) (h curvature ε : ℝ) :
    Tuple Tensor [PolynomialCoefficients 9 d,PolynomialCoefficients 1 e,R0,R0,R0,R0,R0] :=
  .cons A (.cons E (.cons (fun _ => p.1) (.cons (fun _ => p.2)
    (.cons (fun _ => h) (.cons (fun _ => curvature) (.cons (fun _ => ε) .nil))))))

theorem polynomialAllowance_eval (source : TensorMap Γ
    [PolynomialCoefficients 9 d,PolynomialCoefficients 1 e,R0,R0,R0,R0,R0])
    (env : Tuple Tensor Γ) (A : Tensor (PolynomialCoefficients 9 d))
    (E : Tensor (PolynomialCoefficients 1 e)) (p : ℝ × ℝ) (h curvature ε : ℝ)
    (value : source.eval env = polynomialArguments A E p h curvature ε) :
    (polynomialAllowance d e source).eval env =
      secantArguments (polyTensorAt A p) ‖polyTensorAt E p 0‖ h curvature ε := by
  simp only [polynomialAllowance, pipeMaps_eval, pairMaps_eval, value]
  change ((evaluatePolynomials 9 d).eval
    (.cons A (.cons (fun _ => p.1) (.cons (fun _ => p.2) .nil)))).append
      (allowance.eval (((evaluatePolynomials 1 e).eval
        (.cons E (.cons (fun _ => p.1) (.cons (fun _ => p.2) .nil)))).append
        (.cons (fun _ => h) (.cons (fun _ => curvature) (.cons (fun _ => ε) .nil))))) = _
  rw [evaluatePolynomials_eval, evaluatePolynomials_eval]
  let tail : Tuple Tensor [R0,R0,R0] := .cons (fun _ => h)
    (.cons (fun _ => curvature) (.cons (fun _ => ε) .nil))
  let pack (b : Tensor R0) : Tuple Tensor [CVec 9,R0,R0,R0,R0] :=
    .cons (fun o => polyTensorAt A p (o 0)) (.cons b tail)
  apply congrArg pack
  funext o
  change (∑ j : Coord [1], Real.sqrt ((polyTensorAt E p (j 0)).re ^ 2 +
    (polyTensorAt E p (j 0)).im ^ 2)) = ‖polyTensorAt E p 0‖
  rw [sumVector, Fin.sum_univ_one]
  simp [Complex.norm_def, Complex.normSq_apply, sq, vecCoord]

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

def actuatorCoefficients (A : Profiles D d) (K : Fin D.mesh.count)
    (i : Fin k) (ι : Label) : Tensor (PolynomialCoefficients 9 d) := by
  classical
  exact fun u => if h : ι ∈ A.labels then
    let c := (finProdFinEquiv : Grad ≃ Fin 9).symm (u 0)
    A.coefficients K (profileCoord (Fintype.equivFin A.labels ⟨ι,h⟩)
      (finSumFinEquiv (Sum.inl i)) c.1 c.2 (u 1) (u 2))
    else 0

theorem actuatorCoefficients_at (A : Profiles D d) (K : Fin D.mesh.count)
    (i : Fin k) (ι : Label) (p : ℝ × ℝ) :
    polyTensorAt (actuatorCoefficients A K i ι) p =
      flattenGrad (fun c => A.decode K (.inl i) ι p c.1 c.2) := by
  classical
  funext j
  unfold polyTensorAt actuatorCoefficients flattenGrad Profiles.decode Profiles.poly
  by_cases h : ι ∈ A.labels
  · simp only [dite_eq_left h, Function.comp_apply]
    rfl
  · simp [h, physical]

def envelopeCoefficients (B : ErrorTables R e) (K : Fin D.mesh.count)
    (ι : R.pairSlackLabels K) (i : Fin k) : Tensor (PolynomialCoefficients 1 e) :=
  fun u => B.envelope K (Fin.cases (Fintype.equivFin (R.pairSlackLabels K) ι)
    (Fin.cases i (Fin.cases (u 1) (Fin.cases (u 2) (fun j => Fin.elim0 j)))))

theorem envelopeCoefficients_at (B : ErrorTables R e) (K : Fin D.mesh.count)
    (ι : R.pairSlackLabels K) (i : Fin k) (p : ℝ × ℝ) :
    polyTensorAt (envelopeCoefficients B K ι i) p 0 = atPoint p (B.polynomial K ι i) := rfl

/-- Connect the finite region to the polynomial and compact-field tables
used for the surrogate derivative check. Storing the zero coefficient table
also covers every exact off-slack row. -/
theorem secantChecks_of_polynomial_row (s : Sampler D) (A : Profiles D d) (K : Fin D.mesh.count)
    (i : Fin k) (ι : Label) (E : Poly) (q : Tensor (PolynomialCoefficients 1 e))
    {radius curvature : ℝ}
    (point : TensorMap (P :: T) [s.payload i,R0,Vec 3,R0])
    (source : TensorMap (P :: T)
      [PolynomialCoefficients 9 d,PolynomialCoefficients 1 e,R0,R0,R0,R0,R0])
    (data : Tensor P) (x : (ℝ × ℝ) → ℝ → ℝ → Tuple Tensor T)
    (pointRead : ∀ p h ε, point.eval (.cons data (x p h ε)) =
      incrementInputs (s.data i) 0 (planePoint p) h)
    (sourceRead : ∀ p h ε, source.eval (.cons data (x p h ε)) =
      polynomialArguments (actuatorCoefficients A K i ι) q p h curvature ε)
    (envelopeRead : ∀ p, polyTensorAt q p 0 = atPoint p E)
    (check : ∀ p ∈ (D.mesh.box K).rect, ∀ h ∈ Set.Ioo (0 : ℝ) radius, ∀ ε > 0,
      (secantRow (s.velocity i ι) point (polynomialAllowance d e source)).Mem data (x p h ε)) :
    SecantChecks s A K i ι E radius curvature := by
  apply secantChecks_of_row s A K i ι E point (polynomialAllowance d e source) data x pointRead _ check
  intro p h ε
  rw [polynomialAllowance_eval source _ _ _ _ _ _ _ (sourceRead p h ε),
    actuatorCoefficients_at, envelopeRead]

end
end AlpogeBuckmaster.Translation.PairSurrogate
