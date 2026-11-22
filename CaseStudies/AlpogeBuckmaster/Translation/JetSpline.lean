import Translation.RealNode

namespace AlpogeBuckmaster.Translation.JetSpline
open NumericalCertificates RealNode

/-- The stored nodal orders run from zero through order, inclusive. -/
structure Axis where
  cells : Nat
  order : Nat
  bubbles : Nat

def Axis.depth (a : Axis) := a.order + 1
def Axis.nodes (a : Axis) := (a.cells + 1) * a.depth
def Axis.width (a : Axis) := a.nodes + a.cells * a.bubbles

/-- Two knot vectors followed by row-major interleaved real and imaginary
coefficients. A row/column index first enumerates (node,order), then
(cell,bubble). Non-enumerated source coefficients decode to zero. -/
abbrev Data (t x : Axis) :=
  Vec ((t.cells+1) + (x.cells+1) + 2*t.width*x.width)

private def natR (n : Nat) : Expr V .real := .toReal (.integer n)
private def absR (z : Expr V .real) := Expr.sqrt (z^2)

private def knots (a : Axis) (offset : Nat) (w : Slot Γ (Vec total)) : Step Γ (Vec (a.cells+1)) :=
  ∑ᵀ (i) over [w[k] as z] => kronecker k (.integer offset + i) * z

private def gaps (a : Axis) (k : Slot Γ (Vec (a.cells+1))) : Step Γ (Vec a.cells) :=
  ∑ᵀ (i) over [k[j] as z] => (kronecker j (i+1) - kronecker j i) * z

private def endpoint (k : Slot Γ (Vec m)) (i : Nat) (v : Int) (ε : Slot Γ R0) : Step Γ R0 :=
  ∑ᵀ () over [k[j] as z, ε[] as e] => kronecker j (.integer i) * (e - absR (z - Expr.toReal (.integer v)))

/-- Mesh part of IsJetClass on [0,1] × [-1,1]. Minimum derivative orders
are enforced by choosing axis orders at least as large as the required ones. -/
def mesh (t x : Axis) : Certificate (Data t x) [R0] where
  premise := ⟨[[]], tensorMap [_w, ε] => yieldTensors [ε]⟩
  conclusion := ⟨[[t.cells], [x.cells], [], [], [], []], tensorMap [w, ε] =>
    letTensor tk : Vec (t.cells+1) := knots t 0 w;
    letTensor xk : Vec (x.cells+1) := knots x (t.cells+1) w;
    letTensor tg : Vec t.cells := gaps t tk;
    letTensor xg : Vec x.cells := gaps x xk;
    letTensor t0 : R0 := endpoint tk 0 0 ε;
    letTensor t1 : R0 := endpoint tk t.cells 1 ε;
    letTensor x0 : R0 := endpoint xk 0 (-1) ε;
    letTensor x1 : R0 := endpoint xk x.cells 1 ε;
    yieldTensors [tg, xg, t0, t1, x0, x1]⟩

private def sumR (n : Nat) (f : Nat → Expr V .real) : Expr V .real :=
  (List.range n).foldl (fun acc j => acc + f j) 0

/-- Coefficient of h^k in (z+s*h)^p. -/
private def affinePower (p k : Nat) (z s : Expr V .real) : Expr V .real :=
  natR (p.choose k) * z^(p-k) * s^k

/-- Physical derivative of one endpoint basis. u runs from 0 at this endpoint
to 1 at the opposite endpoint, with signed physical width w. -/
private def nodal (depth p deriv : Nat) (u w : Expr V .real) : Expr V .real :=
  natR deriv.factorial * w^p / natR p.factorial *
    sumR (depth-p) (fun s => natR ((depth-1+s).choose s) *
      sumR (deriv+1) (fun j => affinePower (p+s) j u (1/w) *
        affinePower depth (deriv-j) (1-u) (-1/w)))

private def bubble (depth s deriv : Nat) (z lo hi : Expr V .real) : Expr V .real :=
  natR deriv.factorial * sumR (deriv+1) (fun j =>
    affinePower depth j (z-lo) 1 * sumR (deriv-j+1) (fun k =>
      affinePower depth k (hi-z) (-1) * affinePower s (deriv-j-k) (z-(hi+lo)/2) 1))

private def basis (a : Axis) (deriv : Nat) (i h : Expr V .int)
    (lo hi u : Expr V .real) : Expr V .real :=
  let w := hi-lo
  sumR a.depth (fun p =>
    kronecker h (i * .integer a.depth + .integer p) * nodal a.depth p deriv u w +
    kronecker h ((i+1) * .integer a.depth + .integer p) * nodal a.depth p deriv (1-u) (-w)) +
  sumR a.bubbles (fun s =>
    kronecker h (.integer a.nodes + i * .integer a.bubbles + .integer s) *
      bubble a.depth s deriv (lo + w*u) lo hi)

/-- Projection of unrestricted tests onto the closed cell coordinate. -/
private def minUnit (z : Expr V .real) : Expr V .real :=
  let u := (z + absR z)/2
  (u + 1 - absR (u-1))/2

private def basisTable (a : Axis) (deriv : Nat) (k : Slot Γ (Vec (a.cells+1))) (s : Slot Γ R0) :
    Step Γ (Mat a.cells a.width) :=
  ∑ᵀ (i,h) over [k[j] as lo, k[l] as hi, s[] as v] =>
    kronecker j i * kronecker l (i+1) * basis a deriv i h lo hi (minUnit v)

private def coefficients (t x : Axis) (w : Slot Γ (Data t x)) :
    Step Γ ⟨.complex,[t.width,x.width]⟩ :=
  ∑ᵀ (i,j) over [w[h] as z] =>
    let ix := .integer (t.cells+1+(x.cells+1)) + 2*(i * .integer x.width+j)
    Expr.pair (kronecker h ix * z) (kronecker h (ix+1) * z)

/-- All cell traces of the indicated physical mixed derivative of toSpline.
Each pair of unrestricted test scalars covers the closed reference square on
every cell. At a knot these are one-sided polynomial traces. -/
def evaluate (t x : Axis) (dt dx : Nat) :
    TensorMap [Data t x, R0, R0] [⟨.complex,[t.cells,x.cells]⟩] :=
  tensorMap [w,u,v] =>
    letTensor tk : Vec (t.cells+1) := knots t 0 w;
    letTensor xk : Vec (x.cells+1) := knots x (t.cells+1) w;
    letTensor tb : Mat t.cells t.width := basisTable t dt tk u;
    letTensor xb : Mat x.cells x.width := basisTable x dx xk v;
    letTensor c : ⟨.complex,[t.width,x.width]⟩ := coefficients t x w;
    letTensor result : ⟨.complex,[t.cells,x.cells]⟩ :=
      ∑ᵀ (i,j) over [c[p,q] as z, tb[i,p] as a, xb[j,q] as b] => z * Expr.toComplex (a*b);
    yieldTensors [result]

/-- Value and first physical derivative of every univariate basis function
at a common chart coordinate. Sum the increments up to the clamped point and
include the first left endpoint. At shared knots the increments telescope
through order a.order. The mesh must satisfy its certificate. -/
private def pointBasis (a : Axis) (k : Slot Γ (Vec (a.cells+1))) (z : Slot Γ R0) :
    Step Γ (Mat 2 a.width) :=
  ∑ᵀ (o,h) over [k[i] as lo, k[j] as hi, z[] as y] =>
    let u := minUnit ((y-lo)/(hi-lo))
    let increment := fun order =>
      basis a order i h lo hi u - (1-kronecker i 0) * basis a order i h lo hi 0
    kronecker j (i+1) * (kronecker o 0 * increment 0 + kronecker o 1 * increment 1)

/-- Value, radial-chart partial and height-chart partial at the same physical
chart point, in the chart rectangle. Each spline can have its own mesh. -/
def firstJet (t x : Axis) (_ht : 1 ≤ t.order) (_hx : 1 ≤ x.order) :
    TensorMap [Data t x, R0, R0] [⟨.complex,[3]⟩] :=
  tensorMap [w,u,v] =>
    letTensor tk : Vec (t.cells+1) := knots t 0 w;
    letTensor xk : Vec (x.cells+1) := knots x (t.cells+1) w;
    letTensor tb : Mat 2 t.width := pointBasis t tk u;
    letTensor xb : Mat 2 x.width := pointBasis x xk v;
    letTensor c : ⟨.complex,[t.width,x.width]⟩ := coefficients t x w;
    letTensor values : ⟨.complex,[3]⟩ :=
      ∑ᵀ (d) over [c[p,q] as v0, tb[i,p] as a, xb[j,q] as b] =>
        v0 * Expr.toComplex (a*b*(kronecker d 0*kronecker i 0*kronecker j 0 +
          kronecker d 1*kronecker i 1*kronecker j 0 + kronecker d 2*kronecker i 0*kronecker j 1));
    yieldTensors [values]

private def modulus (z : Expr V .complex) := Expr.sqrt (z.re^2 + z.im^2)

private def reflected (odd conjugate : Bool) (p : Expr V .int) (z : Expr V .complex) :=
  let z' := if conjugate then Expr.pair z.re (-z.im) else z
  let sign : Expr V .complex := 2 * kronecker (p % 2) 0 - 1
  (if odd then -sign else sign) * z'

/-- Reflection about x=0, on both the knots and the shared coefficient table.
The two index families reflect about different endpoints (nodes versus cells).
Use ordinary odd reflection for type-two stream/swirl and conjugate reflection
with the appropriate parity for self-conjugate-flipped type-one keys. -/
def reflection (t x : Axis) (odd conjugate : Bool) : TensorMap [Data t x, R0]
    [Vec (x.cells+1), ⟨.real,[t.width,x.cells+1,x.depth]⟩,
      ⟨.real,[t.width,x.cells,x.bubbles]⟩] :=
  tensorMap [w,ε] =>
    letTensor k : Vec (x.cells+1) := knots x (t.cells+1) w;
    letTensor c : ⟨.complex,[t.width,x.width]⟩ := coefficients t x w;
    letTensor symDiff : Vec (x.cells+1) := ∑ᵀ (i) over [k[j] as v] =>
      (kronecker j i + kronecker j (.integer x.cells-i)) * v;
    letTensor sym : Vec (x.cells+1) := ∑ᵀ (i) over [symDiff[i] as z, ε[] as e] => e - absR z;
    letTensor nodeDiff : ⟨.complex,[t.width,x.cells+1,x.depth]⟩ :=
      ∑ᵀ (r,i,p) over [c[r,j] as z] =>
        kronecker j ((.integer x.cells-i) * .integer x.depth+p) * z -
        kronecker j (i * .integer x.depth+p) * reflected odd conjugate p z;
    letTensor bubbleDiff : ⟨.complex,[t.width,x.cells,x.bubbles]⟩ :=
      ∑ᵀ (r,i,p) over [c[r,j] as z] =>
        kronecker j (.integer x.nodes + (.integer x.cells-1-i) * .integer x.bubbles+p) * z -
        kronecker j (.integer x.nodes + i * .integer x.bubbles+p) * reflected odd conjugate p z;
    letTensor nr : ⟨.real,[t.width,x.cells+1,x.depth]⟩ :=
      ∑ᵀ (r,i,p) over [nodeDiff[r,i,p] as z, ε[] as e] => e - modulus z;
    letTensor br : ⟨.real,[t.width,x.cells,x.bubbles]⟩ :=
      ∑ᵀ (r,i,p) over [bubbleDiff[r,i,p] as z, ε[] as e] => e - modulus z;
    yieldTensors [sym, nr, br]

/-- VanishesAtStart and HasRealCoef are independent conditions. A caller
selects the outputs required by the symmetry class of its field key. -/
def startAndReality (t x : Axis) : TensorMap [Data t x, R0] [Vec x.width, Mat t.width x.width] :=
  tensorMap [w,ε] =>
    letTensor c : ⟨.complex,[t.width,x.width]⟩ := coefficients t x w;
    letTensor start : Vec x.width := ∑ᵀ (j) over [c[i,j] as z, ε[] as e] =>
      kronecker i 0 * (e-modulus z);
    letTensor reality : Mat t.width x.width := ∑ᵀ (i,j) over [c[i,j] as z, ε[] as e] =>
      e-absR z.im;
    yieldTensors [start, reality]

end AlpogeBuckmaster.Translation.JetSpline
