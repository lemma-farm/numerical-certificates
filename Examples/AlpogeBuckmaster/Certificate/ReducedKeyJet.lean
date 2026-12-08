import Batteries.Tactic.OpenPrivate
import Certificate.ReducedJet
import Certificate.Splines
import Mathlib.Data.Nat.Choose.Basic

namespace AlpogeBuckmaster.Translation.ReducedJet
open NumericalCertificates RealNode
open ProfileKey (C0 C3 Layout Key Prepared AxisData)
open private jetInputs radialSize polarSize entry slice baseInputs axisOffset from Certificate.ProfileKey
open private constant addValues from Certificate.ReducedJet
open private liftRefs inputRefs from NumericalCertificates.DSL

abbrev SlopeInputs (s : Layout) := TensorMap (Prepared s) [R0,R0,R0]

private def number (z : ℤ) : TensorMap Γ [C0] :=
  constant (Expr.toComplex (Expr.toReal (.integer z)))

private def toComplex (i : Slot Γ R0) : TensorMap Γ [C0] :=
  .bind (∑ᵀ over [i] => Expr.toComplex i) (.ret (.cons .here .nil))

private def chartOperand (s : Layout) (slope : SlopeInputs s) (source : Source) (dt dx : ℕ) :
    TensorMap (Prepared s) [C0] :=
  match source, dt, dx with
  | .radialCoordinate, 0, 0 => toComplex Slot.here.next
  | .radialCoordinate, 1, 0 => number 1
  | .heightCoordinate, 0, 0 => toComplex Slot.here.next.next
  | .heightCoordinate, 0, 1 => number 1
  | .slope, 0, 0 => slope.pipeMaps (toComplex .here)
  | .slope, 1, 0 => slope.pipeMaps (toComplex Slot.here.next)
  | .slope, 2, 0 => slope.pipeMaps (toComplex Slot.here.next.next)
  | .primary, a, b => (jetInputs s (ProfileKey.radial s) (radialSize s)).pipeMaps
      (JetSpline.interiorDerivative s.radialT s.radialX a b)
  | .secondary, a, b => (jetInputs s (ProfileKey.polar s) (polarSize s)).pipeMaps
      (JetSpline.interiorDerivative s.polarT s.polarX a b)
  | _, _, _ => number 0

/-- The chart value and its first two partials read the same two packed
jet blocks as the pointwise nonaxisymmetric evaluator. -/
def nonaxisKey (s : Layout) (κ : Key) (slope : SlopeInputs s) :
    TensorMap [ProfileKey.Data s,Vec s.parameters,R0,Vec 3] [C3,C3,C3,C3,C3,C3] :=
  (ProfileKey.prepare s).pipeMaps
    (chartJet (nonaxis ((ProfileKey.azimuthOrder : ℤ)*κ.azimuth) (κ.extraLow+2) (κ.extraHigh+1))
      (chartOperand s slope))

private def rint (n : ℤ) : Expr V .real := Expr.toReal (.integer n)

private def originTerm (j : Expr V .int) (k p : ℕ) (t e : Expr V .real) : Expr V .real :=
  Expr.sumRange (k+1) fun i =>
    rint (Nat.choose k i * Nat.descFactorial p i) * (t-e)^(p-i) *
      Splines.derivativeAt j (k-i) t

private def originInputs (s : Layout) (d : ℕ) :
    TensorMap [AxisData s d,R0] [Vec (d+1),R0,R0] :=
  tensorMap [w,t] =>
    letTensor e : R0 := entry w (axisOffset s+2);
    letTensor c : Vec (d+1) := slice w (axisOffset s+3);
    yieldTensors [c,t,e]

private def originPolynomialJet (degree k : ℕ) (whole : Bool) :
    TensorMap [Vec (degree+1),R0,R0] [C0] :=
  tensorMap [coeff,t,edge] =>
    letTensor value : C0 := ∑ᵀ over [coeff[j] as c,t,edge] =>
      Expr.toComplex (if whole then c*originTerm j k 1 t 0
        else c*originTerm j k 3 t edge*(1-JetSpline.positiveSide (t-edge)));
    yieldTensors [value]

private def originConstantJet (degree k : ℕ) (whole : Bool) :
    TensorMap [Vec (degree+1),R0,R0] [C0] :=
  tensorMap [coeff,_t,edge] =>
    letTensor c₀ : R0 := entry coeff 0;
    letTensor tail : C0 := ∑ᵀ over [edge,c₀] =>
      Expr.toComplex (if k = 0 then if whole then 1 else 1+edge^3*c₀ else 0);
    yieldTensors [tail]

/-- On the whole-chart branch the origin uses 1+tQ(t). On the joined branch
it uses the polynomial inside the edge and the constant tail outside. -/
def originDerivative (s : Layout) (degree k : ℕ) (whole : Bool) :
    TensorMap [AxisData s degree,R0] [C0] :=
  (originInputs s degree).pipeMaps <|
    ((originPolynomialJet degree k whole).pairMaps (originConstantJet degree k whole)).pipeMaps addValues

private abbrev AxisPrepared (s : Layout) (degree : ℕ) := AxisData s degree :: Prepared s

private def prepareAxis (s : Layout) (degree : ℕ) :
    TensorMap [AxisData s degree,Vec s.parameters,R0,Vec 3] (AxisPrepared s degree) :=
  let keep : TensorMap [AxisData s degree,Vec s.parameters,R0,Vec 3] [AxisData s degree] :=
    tensorMap [w,_q,_σ,_y] => yieldTensors [w]
  keep.pairMaps ((baseInputs s degree).pipeMaps (ProfileKey.prepare s))

private def axisBaseInput (s : Layout) (degree : ℕ) :
    TensorMap (AxisPrepared s degree) (Prepared s) :=
  .ret (liftRefs (AxisData s degree) (inputRefs (Prepared s)))

private def axisOperands (s : Layout) (degree : ℕ) (whole : Bool) (slope : SlopeInputs s)
    (a : Source) (dt dx : ℕ) : TensorMap (AxisPrepared s degree) [C0] :=
  match a, dt, dx with
  | .origin, k, 0 =>
    let project : TensorMap (AxisPrepared s degree) [AxisData s degree,R0] :=
      tensorMap [w,_base,t,_x,_y,_r,_sq,_q,_σ] => yieldTensors [w,t]
    project.pipeMaps (originDerivative s degree k whole)
  | .axisCoefficient, 0, 0 =>
    tensorMap [w,_base,_t,_x,_y,_r,_sq,_q,_σ] =>
      letTensor a : R0 := entry w (axisOffset s);
      letTensor b : R0 := entry w (axisOffset s+1);
      letTensor z : C0 := ∑ᵀ over [a,b] => Expr.pair a b;
      yieldTensors [z]
  | a, dt, dx => (axisBaseInput s degree).pipeMaps (chartOperand s slope a dt dx)

/-- Axisymmetric chart derivatives use both spline jets and the same packed
origin coefficients and axis amplitude as the pointwise field. -/
def axisKey (s : Layout) (degree extraHigh : ℕ) (whole : Bool) (slope : SlopeInputs s) :
    TensorMap [AxisData s degree,Vec s.parameters,R0,Vec 3] [C3,C3,C3,C3,C3,C3] :=
  (prepareAxis s degree).pipeMaps
    (chartJet (axis (extraHigh+1)) (axisOperands s degree whole slope))

end AlpogeBuckmaster.Translation.ReducedJet
