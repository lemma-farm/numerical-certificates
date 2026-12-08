import Certificate.JetInterior
import Certificate.ProfileKey

namespace AlpogeBuckmaster.Translation.ReducedJet
open NumericalCertificates RealNode
open ProfileKey (C0 C3)

inductive Source where
  | radialCoordinate | heightCoordinate | slope
  | origin | axisCoefficient | primary | secondary
  deriving DecidableEq

/-- The paper's weighted component formulas use only sums and products of
scalar inputs and their compact-chart partials. Keep derivatives on the
input atoms so every differentiated formula compiles to finite arithmetic. -/
inductive Formula where
  | integer (z : ℤ)
  | imaginary (denominator : ℤ)
  | source (s : Source) (dt dx : ℕ)
  | neg (u : Formula)
  | add (u v : Formula)
  | mul (u v : Formula)
  | pow (u : Formula) (n : ℕ)

instance (n : ℕ) : OfNat Formula n := ⟨.integer n⟩
instance : Neg Formula := ⟨.neg⟩
instance : Add Formula := ⟨.add⟩
instance : Sub Formula := ⟨fun a b => a + -b⟩
instance : Mul Formula := ⟨.mul⟩
instance : Pow Formula Nat := ⟨.pow⟩

inductive Axis where
  | radial | height

def Axis.advance (a : Axis) (dt dx : ℕ) : ℕ × ℕ :=
  match a with
  | .radial => (dt+1,dx)
  | .height => (dt,dx+1)

def Formula.partial (a : Axis) : Formula → Formula
  | .integer _ | .imaginary _ => 0
  | .source s dt dx => .source s (a.advance dt dx).1 (a.advance dt dx).2
  | .neg u => -u.partial a
  | .add u v => u.partial a + v.partial a
  | .mul u v => u.partial a * v + u * v.partial a
  | .pow _ 0 => 0
  | .pow u (n+1) => .integer (n+1) * u^n * u.partial a

def Formula.mixed (dt dx : ℕ) (f : Formula) : Formula :=
  (Formula.partial .height)^[dx] ((Formula.partial .radial)^[dt] f)

private def t : Formula := .source .radialCoordinate 0 0
private def x : Formula := .source .heightCoordinate 0 0
private def weight (low high : ℕ) : Formula := t^low * (1-t)^high
private def primary : Formula := .source .primary 0 0
private def secondary : Formula := .source .secondary 0 0
private def polar : Formula := 1-x*x
private def shift : Formula := 2 + .imaginary 1 * .source .slope 0 0

private def scaled (f : Formula) : Formula :=
  t*(1-t)*f.partial .radial + shift*f

/-- Reduced velocities ρ, θ, φ in the nonaxisymmetric branch. -/
def nonaxis (m : ℤ) (low high : ℕ) : Fin 3 → Formula :=
  let r := weight low high * polar^2 * primary
  let p := weight low high * polar^2 * secondary
  ![r, p, .imaginary m * (scaled r - (polar*p).partial .height)]

/-- Reduced velocities in the axisymmetric stream and swirl branch. -/
def axis (high : ℕ) : Fin 3 → Formula :=
  let p := weight 1 high
  let f := .source .axisCoefficient 0 0 * .source .origin 0 0 * x + primary
  ![-(p*(polar*f).partial .height), -scaled (p*f), p*secondary]

private def constant (e : Expr (Variable [] []) .complex) : TensorMap Γ [C0] :=
  .bind (.sum .nil e) (.ret (.cons .here .nil))

private def negate : TensorMap [C0] [C0] :=
  tensorMap [u] =>
    letTensor out : C0 := ∑ᵀ over [u] => -u;
    yieldTensors [out]

private def addValues : TensorMap [C0,C0] [C0] :=
  tensorMap [u,v] =>
    letTensor out : C0 := ∑ᵀ over [u,v] => u+v;
    yieldTensors [out]

private def multiply : TensorMap [C0,C0] [C0] :=
  tensorMap [u,v] =>
    letTensor out : C0 := ∑ᵀ over [u,v] => u*v;
    yieldTensors [out]

private def power (n : ℕ) : TensorMap [C0] [C0] :=
  tensorMap [u] =>
    letTensor out : C0 := ∑ᵀ over [u] => u^n;
    yieldTensors [out]

def Formula.compile (inputs : Source → ℕ → ℕ → TensorMap Γ [C0]) : Formula → TensorMap Γ [C0]
  | .integer z => constant (Expr.toComplex (Expr.toReal (.integer z)))
  | .imaginary m => constant (Expr.pair 0 (1 / Expr.toReal (.integer m)))
  | .source s a b => inputs s a b
  | .neg u => (u.compile inputs).pipeMaps negate
  | .add u v => ((u.compile inputs).pairMaps (v.compile inputs)).pipeMaps addValues
  | .mul u v => ((u.compile inputs).pairMaps (v.compile inputs)).pipeMaps multiply
  | .pow u n => (u.compile inputs).pipeMaps (power n)

private def pack : TensorMap [C0,C0,C0] [C3] :=
  tensorMap [r,p,a] =>
    letTensor out : C3 := ∑ᵀ (i) over [r,p,a] => δ[i,0]*r + δ[i,1]*p + δ[i,2]*a;
    yieldTensors [out]

def evaluate (f : Fin 3 → Formula) (inputs : Source → ℕ → ℕ → TensorMap Γ [C0]) (dt dx : ℕ) :
    TensorMap Γ [C3] :=
  let component (i : Fin 3) := ((f i).mixed dt dx).compile inputs
  ((component 0).pairMaps ((component 1).pairMaps (component 2))).pipeMaps pack

/-- Chart reduced value, t and x derivatives, then tt, tx and xx derivatives. -/
def chartJet (f : Fin 3 → Formula) (inputs : Source → ℕ → ℕ → TensorMap Γ [C0]) :
    TensorMap Γ [C3,C3,C3,C3,C3,C3] :=
  (evaluate f inputs 0 0).pairMaps ((evaluate f inputs 1 0).pairMaps
    ((evaluate f inputs 0 1).pairMaps ((evaluate f inputs 2 0).pairMaps
      ((evaluate f inputs 1 1).pairMaps (evaluate f inputs 0 2)))))

/-- Chain the chart jet with both directional coordinate derivatives and
their mixed derivative. The complex outputs are value, dv, dw and dvdw. -/
def directional : TensorMap [C3,C3,C3,C3,C3,C3,R0,R0,R0,R0,R0,R0] [C3,C3,C3,C3] :=
  tensorMap [u,ut,ux,utt,utx,uxx,tv,xv,tw,xw,tvw,xvw] =>
    letTensor dv : C3 := ∑ᵀ (i) over [ut[i],ux[i],tv,xv] =>
      Expr.toComplex tv * ut + Expr.toComplex xv * ux;
    letTensor dw : C3 := ∑ᵀ (i) over [ut[i],ux[i],tw,xw] =>
      Expr.toComplex tw * ut + Expr.toComplex xw * ux;
    letTensor dvw : C3 := ∑ᵀ (i) over [ut[i],ux[i],utt[i],utx[i],uxx[i],tv,xv,tw,xw,tvw,xvw] =>
      Expr.toComplex (tv*tw)*utt + Expr.toComplex (tv*xw+xv*tw)*utx +
      Expr.toComplex (xv*xw)*uxx + Expr.toComplex tvw*ut + Expr.toComplex xvw*ux;
    yieldTensors [u,dv,dw,dvw]

end AlpogeBuckmaster.Translation.ReducedJet
