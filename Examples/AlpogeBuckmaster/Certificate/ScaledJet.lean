import Certificate.JetSpline

namespace AlpogeBuckmaster.Translation.ScaledJet
open NumericalCertificates RealNode
open JetSpline (Axis)

/-- Integral coefficient of `(X-1)^p (X+1)^q` at degree `s`. -/
def shiftedCoeff (p q s : ℕ) : ℤ :=
  ∑ m ∈ Finset.range (s+1), (-1 : ℤ)^(p-m) * (p.choose m : ℤ) * (q.choose (s-m) : ℤ)

/-- The symmetric Jacobi coefficient before the common division by `2^j`. -/
def jacobiNumerator (α j s : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (j+1), (((j+α).choose i * (j+α).choose (j-i) : ℕ) : ℤ) * shiftedCoeff (j-i) i s

def jacobiCoeff (α j s : ℕ) : Expr V .real :=
  ((1 : Expr V .real) / 2)^j * Expr.toReal (.integer (jacobiNumerator α j s))

def widths (a : Axis) (v : Slot Γ (Vec (a.cells+1))) : Step Γ (Vec a.cells) :=
  ∑ᵀ (i) over [v[k] as w] => (δ[k,i+1] - δ[k,i]) * w

def nodeEntries (a : Axis) (scale : Slot Γ (Vec (a.cells+1))) :
    Step Γ (Mat a.width a.width) :=
  ∑ᵀ (row,col) over [scale[i] as l] => δ[row,col] *
    Expr.sumRange a.depth (fun p => δ[row,i * .integer a.depth + .integer p] * (1/l)^p)

def bubbleEntries (a : Axis) (width : Slot Γ (Vec a.cells)) (norm : Slot Γ (Vec a.bubbles)) :
    Step Γ (Mat a.width a.width) :=
  ∑ᵀ (row,col) over [width[i] as w,norm[h] as b] =>
    let k := .integer a.nodes + i * .integer a.bubbles
    let factor := Expr.powNat (Expr.div 4 (Expr.powNat w (.literal 2))) (.literal a.depth)
    b * factor * Expr.sumRange a.bubbles (fun s =>
      δ[row,k + .integer s] * (2/w)^s * Expr.sumRange a.bubbles (fun j =>
        δ[col,k + .integer j] * δ[h,.integer j] * jacobiCoeff (2*a.depth) j s))

/-- The forward conversion matrix keeps nodal and bubble index blocks separate. -/
def axis (a : Axis) : TensorMap [Vec (a.cells+1),Vec (a.cells+1),Vec a.bubbles] [Mat a.width a.width] :=
  tensorMap [knots,scale,norm] =>
    letTensor gap : Vec a.cells := widths a knots;
    letTensor nodes : Mat a.width a.width := nodeEntries a scale;
    letTensor bubbles : Mat a.width a.width := bubbleEntries a gap norm;
    letTensor entries : Mat a.width a.width :=
      ∑ᵀ (r,c) over [nodes[r,c] as u, bubbles[r,c] as v] => u + v;
    yieldTensors [entries]

abbrev Coefficients (t x : Axis) : TensorTy := ⟨.complex,[t.width,x.width]⟩

abbrev Input (t x : Axis) :=
  [Vec (t.cells+1),Vec (t.cells+1),Vec t.bubbles,Vec (x.cells+1),Vec (x.cells+1),Vec x.bubbles,
    Coefficients t x]

def contract (t x : Axis) :
    TensorMap [Mat t.width t.width,Mat x.width x.width,Coefficients t x] [Coefficients t x] :=
  tensorMap [tMatrix,xMatrix,c] =>
    letTensor values : Coefficients t x :=
      ∑ᵀ (i,j) over [c[p,q] as z,tMatrix[i,p] as a,xMatrix[j,q] as b] => Expr.toComplex (a*b) * z;
    yieldTensors [values]

/-- Apply both forward axis conversions to the same scaled coefficient table. -/
def convert (t x : Axis) : TensorMap (Input t x) [Coefficients t x] :=
  let ts : TensorMap (Input t x) [Vec (t.cells+1),Vec (t.cells+1),Vec t.bubbles] :=
    tensorMap [tk,tl,tb,_xk,_xl,_xb,_c] => yieldTensors [tk,tl,tb]
  let xs : TensorMap (Input t x) [Vec (x.cells+1),Vec (x.cells+1),Vec x.bubbles] :=
    tensorMap [_tk,_tl,_tb,xk,xl,xb,_c] => yieldTensors [xk,xl,xb]
  let c : TensorMap (Input t x) [Coefficients t x] :=
    tensorMap [_tk,_tl,_tb,_xk,_xl,_xb,c] => yieldTensors [c]
  ((ts.pipeMaps (axis t)).pairMaps ((xs.pipeMaps (axis x)).pairMaps c)).pipeMaps (contract t x)

end AlpogeBuckmaster.Translation.ScaledJet
