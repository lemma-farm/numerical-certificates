import Auxiliary.DefectFieldsQuadratic
import Translation.DefectFieldsCoordinates

namespace AlpogeBuckmaster.Translation.DefectFields
open NumericalCertificates RealNode Breakdown Breakdown.CertCell
open Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
noncomputable section

/-- The real output tensor uses the Cartesian unit vectors of the paper. -/
def asSpace (v : Tensor V3) : Space := WithLp.toLp 2 (fun i => v (vecCoord i))

/-- The first index is the output component and the second is the differentiation direction. -/
def jacobian (W : ℝ → Space → Space) (σ : ℝ) (y : Space) : JacobianEntries :=
  fun i j => (fderiv ℝ (W σ) y (unitVector j)) i

/-- The Hessian entries are taken from the second derivative map supplied to the
paper defect. Only its diagonal in the two direction indices is contracted. -/
def hessian (H : Space →L[ℝ] Space →L[ℝ] Space) : HessianEntries :=
  fun i j l => (H (unitVector j) (unitVector l)) i

/-- Exact data required at the evaluation point, with the gradient of the
unadjusted pressure. The tensor map performs the kinetic correction itself. -/
def centreInput (freq : ℝ) (lam : Fin k → ℝ) (b : Fin k → ℝ → Space → Space)
    (W : ℝ → Space → Space) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (p : ℝ → Space → ℝ) (σ : ℝ) (y : Space) :=
  centreArguments freq lam (fun l i => b l σ y i) (fun i => y i) (fun i => W σ y i)
    (fun i => timeDeriv W σ y i) (jacobian W σ y) (hessian (H σ y))
    (fun i => fderiv ℝ (p σ) y (unitVector i))

def linearInput (freq freqI : ℝ) (lam : Fin k → ℝ) (b : Fin k → ℝ → Space → Space)
    (W Wi : ℝ → Space → Space) (Hi : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (pt : ℝ → Space → ℝ) (σ : ℝ) (y : Space) :=
  linearArguments freq freqI lam (fun l i => b l σ y i) (fun i => y i) (fun i => W σ y i)
    (fun i => Wi σ y i) (fun i => timeDeriv W σ y i) (fun i => timeDeriv Wi σ y i)
    (jacobian W σ y) (jacobian Wi σ y) (hessian (Hi σ y))
    (fun i => fderiv ℝ (pt σ) y (unitVector i))

def quadraticInput (freqI : ℝ) (Wi Wl : ℝ → Space → Space) (σ : ℝ) (y : Space) :=
  quadraticArguments freqI (fun i => Wi σ y i) (fun i => Wl σ y i)
    (fun i => timeDeriv Wl σ y i) (jacobian Wi σ y) (jacobian Wl σ y)

theorem centre_matches (freq : ℝ) (lam : Fin k → ℝ) (b : Fin k → ℝ → Space → Space)
    (W : ℝ → Space → Space) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (p : ℝ → Space → ℝ) (σ : ℝ) (y : Space) (hW : DifferentiableAt ℝ (W σ) y)
    {a : Tuple Tensor [R0,Vec k,Mat k 3,V3,V3,V3,J3,H3,V3]}
    (ha : a = centreInput freq lam b W H p σ y) :
    asSpace (((centre k).eval a).get .here) = centreDefect freq lam b W H p σ y := by
  subst a
  ext i
  change ((centre k).eval (centreInput freq lam b W H p σ y)).get .here (vecCoord i) = _
  simpa only [centreInput, centre_eval, jacobian, hessian] using
    (centreDefect_apply freq lam b W H p σ y hW i).symm

theorem linear_matches (freq freqI : ℝ) (lam : Fin k → ℝ) (b : Fin k → ℝ → Space → Space)
    (W Wi : ℝ → Space → Space) (Hi : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (pt : ℝ → Space → ℝ) (σ : ℝ) (y : Space)
    (hW : DifferentiableAt ℝ (W σ) y) (hWi : DifferentiableAt ℝ (Wi σ) y)
    {a : Tuple Tensor [R0,R0,Vec k,Mat k 3,V3,V3,V3,V3,V3,J3,J3,H3,V3]}
    (ha : a = linearInput freq freqI lam b W Wi Hi pt σ y) :
    asSpace (((linear k).eval a).get .here) = linearDefect freq freqI lam b W Wi Hi pt σ y := by
  subst a
  ext i
  change ((linear k).eval (linearInput freq freqI lam b W Wi Hi pt σ y)).get .here (vecCoord i) = _
  simpa only [linearInput, linear_eval, jacobian, hessian] using
    (linearDefect_apply freq freqI lam b W Wi Hi pt σ y hW hWi i).symm

theorem quadratic_matches (freqI : ℝ) (Wi Wl : ℝ → Space → Space) (σ : ℝ) (y : Space)
    (hWi : DifferentiableAt ℝ (Wi σ) y) (hWl : DifferentiableAt ℝ (Wl σ) y)
    {a : Tuple Tensor [R0,V3,V3,V3,J3,J3]}
    (ha : a = quadraticInput freqI Wi Wl σ y) :
    asSpace ((quadratic.eval a).get .here) = quadraticDefect freqI Wi Wl σ y := by
  subst a
  ext i
  change (quadratic.eval (quadraticInput freqI Wi Wl σ y)).get .here (vecCoord i) = _
  simpa only [quadraticInput, quadratic_eval, jacobian] using
    (quadraticDefect_apply freqI Wi Wl σ y hWi hWl i).symm

section Offset
variable (R : ProfileShapeEntry k) (O : OffsetExpansionEntry k)

/-- Centre profile in the authors’ offset expansion at fixed phase parameters. -/
def centreProfile := shapeInfoField (withOrigin R.params R.centreOrigin) R.centre

/-- Tangent profile in the authors’ offset expansion at fixed phase parameters. -/
def tangentProfile (i : Fin k) :=
  shapeInfoField (withOrigin R.params (R.tangentOrigin i)) (R.tangent i)

def centreCoefficientInput (D : CellLayerData k C nE nM) (Pr : PressureShapeEntry k)
    (σ : ℝ) (y : Space) :=
  centreInput O.freqCentre O.multCentre D.cert.actuator (centreProfile R)
    (shapeHess (withOrigin R.params R.centreOrigin) R.centre)
    (shapePressure R.params Pr.centre) σ y

def linearCoefficientInput (D : CellLayerData k C nE nM) (Pr : PressureShapeEntry k)
    (i : Fin k) (σ : ℝ) (y : Space) :=
  linearInput O.freqCentre (O.freqTangent i) (O.multTangent i) D.cert.actuator
    (centreProfile R) (tangentProfile R i)
    (shapeHess (withOrigin R.params (R.tangentOrigin i)) (R.tangent i))
    (shapePressure R.params (Pr.tangent i)) σ y

def orderedQuadraticInput (i l : Fin k) (σ : ℝ) (y : Space) :=
  quadraticInput (O.freqTangent i) (tangentProfile R i) (tangentProfile R l) σ y

theorem centreCoefficient_matches (D : CellLayerData k C nE nM) (Pr : PressureShapeEntry k)
    (σ : ℝ) (y : Space) (hW : DifferentiableAt ℝ (centreProfile R σ) y)
    {a : Tuple Tensor [R0,Vec k,Mat k 3,V3,V3,V3,J3,H3,V3]}
    (ha : a = centreCoefficientInput R O D Pr σ y) :
    asSpace (((centre k).eval a).get .here) = O.centreCoefficient D R Pr σ y :=
  centre_matches O.freqCentre O.multCentre D.cert.actuator (centreProfile R)
    (shapeHess (withOrigin R.params R.centreOrigin) R.centre)
    (shapePressure R.params Pr.centre) σ y hW ha

theorem linearCoefficient_matches (D : CellLayerData k C nE nM) (Pr : PressureShapeEntry k)
    (i : Fin k) (σ : ℝ) (y : Space)
    (hW : DifferentiableAt ℝ (centreProfile R σ) y)
    (hWi : DifferentiableAt ℝ (tangentProfile R i σ) y)
    {a : Tuple Tensor [R0,R0,Vec k,Mat k 3,V3,V3,V3,V3,V3,J3,J3,H3,V3]}
    (ha : a = linearCoefficientInput R O D Pr i σ y) :
    asSpace (((linear k).eval a).get .here) = O.linearCoefficient D R Pr i σ y :=
  linear_matches O.freqCentre (O.freqTangent i) (O.multTangent i) D.cert.actuator
    (centreProfile R) (tangentProfile R i)
    (shapeHess (withOrigin R.params (R.tangentOrigin i)) (R.tangent i))
    (shapePressure R.params (Pr.tangent i)) σ y hW hWi ha

theorem orderedQuadratic_matches (i l : Fin k) (σ : ℝ) (y : Space)
    (hWi : DifferentiableAt ℝ (tangentProfile R i σ) y)
    (hWl : DifferentiableAt ℝ (tangentProfile R l σ) y)
    {a : Tuple Tensor [R0,V3,V3,V3,J3,J3]}
    (ha : a = orderedQuadraticInput R O i l σ y) :
    asSpace ((quadratic.eval a).get .here) = O.orderedQuadratic R i l σ y :=
  quadratic_matches (O.freqTangent i) (tangentProfile R i) (tangentProfile R l) σ y hWi hWl ha

/-- Use one ordered evaluation on the diagonal and both orders off the diagonal. -/
theorem quadraticCoefficient_matches (i l : Fin k) (σ : ℝ) (y : Space)
    (hWi : DifferentiableAt ℝ (tangentProfile R i σ) y)
    (hWl : DifferentiableAt ℝ (tangentProfile R l σ) y)
    {a b : Tuple Tensor [R0,V3,V3,V3,J3,J3]}
    (ha : a = orderedQuadraticInput R O i l σ y)
    (hb : i ≠ l → b = orderedQuadraticInput R O l i σ y) :
    (if i = l then asSpace ((quadratic.eval a).get .here)
      else asSpace ((quadratic.eval a).get .here) + asSpace ((quadratic.eval b).get .here)) =
        O.quadraticCoefficient R i l σ y := by
  rw [orderedQuadratic_matches R O i l σ y hWi hWl ha]
  by_cases h : i = l
  · subst l
    simp [OffsetExpansionEntry.quadraticCoefficient]
  · rw [orderedQuadratic_matches R O l i σ y hWl hWi (hb h)]
    simp [OffsetExpansionEntry.quadraticCoefficient, h]

end Offset
end
end AlpogeBuckmaster.Translation.DefectFields
