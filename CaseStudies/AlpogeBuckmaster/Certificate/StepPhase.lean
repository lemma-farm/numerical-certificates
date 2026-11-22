import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.StepPhase
open NumericalCertificates RealNode

/-- For n+2 cells and degree ≤ d, store the chart length, n+3 knots and the
cell-major polynomial table. The step edge is the first interior knot.
Consecutive zero cells below the desired edge can be merged. -/
abbrev Data (n d : Nat) := Vec (1 + (n+3) + (n+2)*(d+1))

private def lengthSlot (w : Slot Γ (Data n d)) : Step Γ R0 :=
  ∑ᵀ () over [w[h] as a] => kronecker h 0 * a

private def knotsSlot (w : Slot Γ (Data n d)) : Step Γ (Vec (n+3)) :=
  ∑ᵀ (i) over [w[h] as a] => kronecker h (1+i) * a

private def coeffSlot (w : Slot Γ (Data n d)) : Step Γ (Mat (n+2) (d+1)) :=
  ∑ᵀ (i,p) over [w[h] as a] =>
    kronecker h (.integer (n+4) + .integer (d+1)*i + p) * a

private def absR (x : Expr V .real) := Expr.sqrt (x^2)
private def minR (x y : Expr V .real) := (x+y-absR (x-y))/2
private def maxR (x y : Expr V .real) := (x+y+absR (x-y))/2

private def jet (o : Nat) (p : Expr V .int) (x : Expr V .real) : Expr V .real :=
  let factor := (List.range o).foldl (fun a k => a * (p - .integer k)) (1 : Expr V .int)
  Expr.toReal factor * x ^ NatExpr.ofInt (p - .integer o)

private def joinDiff (c : Slot Γ (Mat (n+2) (d+1))) (k : Slot Γ (Vec (n+3)))
    (o : Nat) : Step Γ (Vec (n+1)) :=
  ∑ᵀ (i) over [c[j,p] as a, k[h] as x] =>
    kronecker h (i+1) * (kronecker j i - kronecker j (i+1)) * a * jet o p x

private def joinCheck (x : Slot Γ (Vec m)) (slack : Slot Γ R0) : Step Γ (Vec m) :=
  ∑ᵀ (i) over [x[i] as v, slack[] as e] => e - absR v

/-- Sufficient conditions for IsStepProfile with positive chart length. -/
def certificate (n d : Nat) : Certificate (Data n d) [R0] where
  premise := ⟨[[]], tensorMap [_w, ε] => yieldTensors [ε]⟩
  conclusion := ⟨[[], [n+2], [], [], [d+1], [d+1], [n+1], [n+1], [n+1]],
    tensorMap [w, ε] =>
      letTensor L : R0 := lengthSlot (n:=n) (d:=d) w;
      letTensor k : Vec (n+3) := knotsSlot (n:=n) (d:=d) w;
      letTensor c : Mat (n+2) (d+1) := coeffSlot (n:=n) (d:=d) w;
      letTensor gap : Vec (n+2) := ∑ᵀ (i) over [k[h] as x] =>
        (kronecker h (i+1) - kronecker h i) * x;
      letTensor start : R0 := ∑ᵀ () over [k[h] as x, ε[] as e] => kronecker h 0 * (e-absR x);
      letTensor stop : R0 := ∑ᵀ () over [k[h] as x, ε[] as e] =>
        kronecker h (.integer (n+2)) * (e-absR (x-1));
      letTensor zero : Vec (d+1) := ∑ᵀ (p) over [c[i,p] as a, ε[] as e] =>
        kronecker i 0 * (e-absR a);
      letTensor one : Vec (d+1) := ∑ᵀ (p) over [c[i,p] as a, ε[] as e] =>
        kronecker i (.integer (n+1)) * (e-absR (a-kronecker p 0));
      letTensor j0 : Vec (n+1) := joinDiff c k 0;
      letTensor j1 : Vec (n+1) := joinDiff c k 1;
      letTensor j2 : Vec (n+1) := joinDiff c k 2;
      letTensor v0 : Vec (n+1) := joinCheck j0 ε;
      letTensor v1 : Vec (n+1) := joinCheck j1 ε;
      letTensor v2 : Vec (n+1) := joinCheck j2 ε;
      yieldTensors [L, gap, start, stop, zero, one, v0, v1, v2]⟩

/-- An antiderivative for t^p / (t*(1-t)) on (0,1). For p≥1 subtract
the truncated logarithm series through degree p-1 from -log(1-t). -/
private def primitive (d : Nat) (p : Expr V .int) (x : Expr V .real) : Expr V .real :=
  let series := (List.range d).foldl (fun (acc : Expr V .real) k =>
    let j : Nat := k+1
    let diff := 2 * Expr.toReal (p - .integer j) - 1
    let positive := (absR diff + diff) / (2 * absR diff)
    acc + positive * x ^ j / Expr.toReal (.integer j)) 0
  kronecker p 0 * Expr.log x - Expr.log (1-x) - series

/-- Evaluate stepPhase L S s from the same witness. With r = sqrt s and
t = r/(r+L), dr/r becomes dt/(t*(1-t)). The zero first cell is omitted.
For finite r, clamping t to a remaining cell yields an upper endpoint < 1.
The second output is the scaled slope 2*s*(stepPhase)' (s). For s>0 this
equals S.eval t. Summing the polynomial increments recovers that value by
continuity at the knots and the zero first cell. Both vanish at the origin. -/
def evaluate (n d : Nat) : TensorMap [Data n d, R0] [R0, R0] :=
  tensorMap [w, s] =>
    letTensor L : R0 := lengthSlot (n:=n) (d:=d) w;
    letTensor k : Vec (n+3) := knotsSlot (n:=n) (d:=d) w;
    letTensor c : Mat (n+2) (d+1) := coeffSlot (n:=n) (d:=d) w;
    letTensor t : R0 := ∑ᵀ () over [s[] as z, L[] as l] => Expr.sqrt z / (Expr.sqrt z + l);
    letTensor lo : Vec (n+1) := ∑ᵀ (i) over [k[h] as x] => kronecker h (i+1) * x;
    letTensor hi : Vec (n+1) := ∑ᵀ (i) over [k[h] as x] => kronecker h (i+2) * x;
    letTensor stop : Vec (n+1) := ∑ᵀ (i) over [lo[i] as a, hi[i] as b, t[] as u] =>
      maxR a (minR b u);
    letTensor value : R0 := ∑ᵀ () over [c[h,p] as z, lo[i] as a, stop[i] as b] =>
      kronecker h (i+1) * z * (primitive d p b - primitive d p a);
    letTensor scaledSlope : R0 := ∑ᵀ () over [c[h,p] as z, lo[i] as a, stop[i] as b] =>
      kronecker h (i+1) * z * (b ^ NatExpr.ofInt p - a ^ NatExpr.ofInt p);
    yieldTensors [value, scaledSlope]

end AlpogeBuckmaster.Translation.StepPhase
