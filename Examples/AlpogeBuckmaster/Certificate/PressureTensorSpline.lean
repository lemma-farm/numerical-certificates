import Certificate.ChartStepLookup
import Certificate.PressureShape
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.PressureShape
open NumericalCertificates RealNode
open ProfileKey (C0)
open WeightEnclosure (stepIndex)
open Splines (derivativeAt)
open private zeroTest from Certificate.ChartStepLookup

private def splineJetComponent (c : Slot Γ (FieldCoeffs f))
    (ti xi t x : Slot Γ R0) (ot ox : ℕ) : Step Γ C0 :=
  ∑ᵀ over [c[i,j,p,q] as a, ti, xi, t, x] =>
    a * Expr.toComplex (zeroTest (Expr.toReal i-ti) * zeroTest (Expr.toReal j-xi) *
      (derivativeAt p ot t * derivativeAt q ox x))

/-- The selected monomial spline piece and its two chart partial derivatives. -/
def splineJet (f : FieldLayout) :
    TensorMap [Vec (f.nt+1),Vec (f.nx+1),FieldCoeffs f,R0,R0] [C0,C0,C0] :=
  tensorMap [tk,xk,c,t,x] =>
    letTensor ti : R0 := stepIndex f.nt tk t;
    letTensor xi : R0 := stepIndex f.nx xk x;
    letTensor value : C0 := splineJetComponent c ti xi t x 0 0;
    letTensor partialT : C0 := splineJetComponent c ti xi t x 1 0;
    letTensor partialX : C0 := splineJetComponent c ti xi t x 0 1;
    yieldTensors [value,partialT,partialX]

end AlpogeBuckmaster.Translation.PressureShape
