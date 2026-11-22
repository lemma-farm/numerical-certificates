import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.StepPhase
open NumericalCertificates RealNode

/-- For n+2 cells and degree ≤ d, store the chart length, n+3 knots and the
cell-major polynomial table. The step edge is the first interior knot.
Consecutive zero cells below the desired edge can be merged. -/
abbrev Data (n d : Nat) := Vec (1 + (n+3) + (n+2)*(d+1))

def lengthSlot (w : Slot Γ (Data n d)) : Step Γ R0 :=
  ∑ᵀ over [w[h] as a] => δ[h, 0] * a

def knotsSlot (w : Slot Γ (Data n d)) : Step Γ (Vec (n+3)) :=
  ∑ᵀ (i) over [w[h] as a] => δ[h, 1+i] * a

def coeffSlot (w : Slot Γ (Data n d)) : Step Γ (Mat (n+2) (d+1)) :=
  ∑ᵀ (i,p) over [w[h] as a] =>
    δ[h, .integer (n+4) + .integer (d+1)*i + p] * a

private def minR (x y : Expr V .real) := (x+y-|x-y|)/2
private def maxR (x y : Expr V .real) := (x+y+|x-y|)/2

private def jet (o : Nat) (p : Expr V .int) (x : Expr V .real) : Expr V .real :=
  let factor := (List.range o).foldl (fun a k => a * (p - .integer k)) (1 : Expr V .int)
  Expr.toReal factor * x ^ NatExpr.ofInt (p - .integer o)

private def joinDiff (c : Slot Γ (Mat (n+2) (d+1))) (k : Slot Γ (Vec (n+3)))
    (o : Nat) : Step Γ (Vec (n+1)) :=
  ∑ᵀ (i) over [c[j,p] as a, k[h] as x] =>
    δ[h, i+1] * (δ[j, i] - δ[j, i+1]) * a * jet o p x

private def joinCheck (x : Slot Γ (Vec m)) (slack : Slot Γ R0) : Step Γ (Vec m) :=
  ∑ᵀ (i) over [x[i] as v, slack] => slack - |v|

/-- Sufficient conditions for IsStepProfile with positive chart length. -/
def certificate (n d : Nat) : Certificate (Data n d) [R0] where
  premise := ⟨[[]], tensorMap [_w, ε] => yieldTensors [ε]⟩
  conclusion := ⟨[[], [n+2], [], [], [d+1], [d+1], [n+1], [n+1], [n+1]],
    tensorMap [w, ε] =>
      letTensor L : R0 := lengthSlot (n:=n) (d:=d) w;
      letTensor k : Vec (n+3) := knotsSlot (n:=n) (d:=d) w;
      letTensor c : Mat (n+2) (d+1) := coeffSlot (n:=n) (d:=d) w;
      letTensor gap : Vec (n+2) := ∑ᵀ (i) over [k[h] as x] =>
        (δ[h, i+1] - δ[h, i]) * x;
      letTensor start : R0 := ∑ᵀ over [k[h] as x, ε] => δ[h, 0] * (ε-|x|);
      letTensor stop : R0 := ∑ᵀ over [k[h] as x, ε] =>
        δ[h, .integer (n+2)] * (ε-|x-1|);
      letTensor zero : Vec (d+1) := ∑ᵀ (p) over [c[i,p] as a, ε] =>
        δ[i, 0] * (ε-|a|);
      letTensor one : Vec (d+1) := ∑ᵀ (p) over [c[i,p] as a, ε] =>
        δ[i, .integer (n+1)] * (ε-|a-δ[p, 0]|);
      letTensor j0 : Vec (n+1) := joinDiff c k 0;
      letTensor j1 : Vec (n+1) := joinDiff c k 1;
      letTensor j2 : Vec (n+1) := joinDiff c k 2;
      letTensor v0 : Vec (n+1) := joinCheck j0 ε;
      letTensor v1 : Vec (n+1) := joinCheck j1 ε;
      letTensor v2 : Vec (n+1) := joinCheck j2 ε;
      yieldTensors [L, gap, start, stop, zero, one, v0, v1, v2]⟩

def primitiveSeries (p : Expr V .int) (x : Expr V .real) : ℕ → Expr V .real
  | 0 => 0
  | k+1 =>
    let j := k+1
    let diff := 2 * Expr.toReal (p - .integer j) - 1
    let positive := (|diff| + diff) / (2 * |diff|)
    primitiveSeries p x k + positive * x^j / Expr.toReal (.integer j)

/-- An antiderivative for t^p / (t*(1-t)) on (0,1). -/
def primitive (d : ℕ) (p : Expr V .int) (x : Expr V .real) : Expr V .real :=
  δ[p,0] * Expr.log x - Expr.log (1-x) - primitiveSeries p x d

/-- Integrate each cell polynomial between its lower knot and clipped endpoint. -/
def valueStep (c : Slot Γ (Mat (n+2) (d+1))) (lo stop : Slot Γ (Vec (n+1))) : Step Γ R0 :=
  ∑ᵀ over [c[h,p] as z, lo[i] as a, stop[i] as b] =>
    δ[h, i+1] * z * (primitive d p b - primitive d p a)

def normalizedRadius (s L : Slot Γ R0) : Step Γ R0 :=
  ∑ᵀ over [s,L] => Expr.sqrt s / (Expr.sqrt s + L)

def endpointSlots (offset : ℕ) (k : Slot Γ (Vec (n+3))) : Step Γ (Vec (n+1)) :=
  ∑ᵀ (i) over [k[h]] => δ[h, i + .integer offset] * k

def clippedEndpoint (lo hi : Slot Γ (Vec m)) (t : Slot Γ R0) : Step Γ (Vec m) :=
  ∑ᵀ (i) over [lo[i],hi[i],t] => maxR lo (minR hi t)

abbrev IntegralInputs (n d : ℕ) := [Mat (n+2) (d+1),Vec (n+1),Vec (n+1)]

abbrev ChartInputs (n d : ℕ) := [Mat (n+2) (d+1),Vec (n+3),R0,R0]
abbrev ClipInputs (n d : ℕ) := [Mat (n+2) (d+1),Vec (n+1),Vec (n+1),R0]

def tables (n d : ℕ) : TensorMap [Data n d,R0] (ChartInputs n d) :=
  tensorMap [w,s] =>
    letTensor L : R0 := lengthSlot (n:=n) (d:=d) w;
    letTensor k : Vec (n+3) := knotsSlot (n:=n) (d:=d) w;
    letTensor c : Mat (n+2) (d+1) := coeffSlot (n:=n) (d:=d) w;
    yieldTensors [c,k,s,L]

def intervals (n d : ℕ) : TensorMap (ChartInputs n d) (ClipInputs n d) :=
  tensorMap [c,k,s,L] =>
    letTensor t : R0 := normalizedRadius s L;
    letTensor lo : Vec (n+1) := endpointSlots 1 k;
    letTensor hi : Vec (n+1) := endpointSlots 2 k;
    yieldTensors [c,lo,hi,t]

def clip (n d : ℕ) : TensorMap (ClipInputs n d) (IntegralInputs n d) :=
  tensorMap [c,lo,hi,t] =>
    letTensor stop : Vec (n+1) := clippedEndpoint lo hi t;
    yieldTensors [c,lo,stop]

def integralInputs (n d : ℕ) : TensorMap [Data n d,R0] (IntegralInputs n d) :=
  (tables n d).pipeMaps ((intervals n d).pipeMaps (clip n d))

/-- Evaluate stepPhase L S s from the same witness. With r = sqrt s and
t = r/(r+L), dr/r becomes dt/(t*(1-t)). The zero first cell is omitted.
For finite r, clamping t to a remaining cell yields an upper endpoint < 1.
The second output is the scaled slope 2*s*(stepPhase)' (s). For s>0 this
equals S.eval t. Summing the polynomial increments recovers that value by
continuity at the knots and the zero first cell. Both vanish at the origin. -/
def evaluate (n d : Nat) : TensorMap [Data n d, R0] [R0, R0] :=
  let integrate : TensorMap (IntegralInputs n d) [R0,R0] := tensorMap [c,lo,stop] =>
    letTensor value : R0 := valueStep c lo stop;
    letTensor scaledSlope : R0 := ∑ᵀ over [c[h,p] as z, lo[i] as a, stop[i] as b] =>
      δ[h, i+1] * z * (b ^ NatExpr.ofInt p - a ^ NatExpr.ofInt p);
    yieldTensors [value,scaledSlope]
  TensorMap.pipeMaps (integralInputs n d) integrate

end AlpogeBuckmaster.Translation.StepPhase
