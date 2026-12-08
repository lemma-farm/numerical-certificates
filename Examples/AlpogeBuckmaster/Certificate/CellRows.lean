import Certificate.CellPolynomials
import Certificate.ComplexNode

namespace AlpogeBuckmaster.Translation.CellRows
open NumericalCertificates CellPolynomials ComplexNode RealNode
open TensorMap (pipeMaps pairMaps)

/-- One tested label on one physical cell. The first four complex slots store
the real endpoints in their real parts. The remaining entries are the finite
complex test coefficients, in test/component/radial/vertical order. -/
abbrev Data (tests d : Nat) := CVec (4 + tests*3*(d+1)*(d+1))
abbrev Coeff (tests d : Nat) : TensorTy := ⟨.complex,[tests,3,d+1,d+1]⟩
abbrev Tests (tests : Nat) := [R0,R0,R0,CVec tests]

def endpoint (w : Slot Γ (CVec n)) (idx : Nat) : Step Γ R0 :=
  ∑ᵀ over [w[i]] => δ[i, .integer idx]*w.re

def coefficientsAt (tests d offset : Nat) (w : Slot Γ (CVec width)) : Step Γ (Coeff tests d) :=
  ∑ᵀ (t,c,p,q) over [w[j]] =>
    let side : Expr _ .int := .integer (d+1)
    Expr.toComplex (δ[j, Expr.integer offset+((t*3+c)*side+p)*side+q]) * w

abbrev coefficients (tests d : Nat) (w : Slot Γ (Data tests d)) := coefficientsAt tests d 4 w

abbrev Inputs (tests d : Nat) := [Coeff tests d,R0,R0,R0,R0,R0,R0,R0,CVec tests]

def unpack (tests d : Nat) : TensorMap (Data tests d :: Tests tests) (Inputs tests d) :=
  tensorMap [w,ε,r,z,v] =>
    letTensor lo : R0 := endpoint w 0;
    letTensor hi : R0 := endpoint w 1;
    letTensor bottom : R0 := endpoint w 2;
    letTensor top : R0 := endpoint w 3;
    letTensor a : Coeff tests d := coefficients tests d w;
    yieldTensors [a,lo,hi,bottom,top,ε,r,z,v]

private def monomial (x : Expr V .real) (p : Expr V .int) : Expr V .real := x ^ NatExpr.ofInt p

/-- Derivative of a reference-coordinate power with respect to its physical coordinate. -/
def monomialDerivative (x width : Expr V .real) (p : Expr V .int) : Expr V .real :=
  (Expr.toReal p)*monomial x (p-1)*2/width

/-- Restrict the radial and angular components to reference radius -1. -/
def axisTraces (a : Slot Γ (Coeff tests d)) (v : Slot Γ R0) : Step Γ (CMat tests 2) :=
  ∑ᵀ (i,c) over [a[i,c,p,q],v] =>
    a * Expr.toComplex (monomial (-1) p * monomial v q)

def axisMargin (traces : Slot Γ (CMat tests 2)) (ε : Slot Γ R0) (axis : Bool) (c : Fin 2) : Step Γ (Vec tests) :=
  ∑ᵀ (i) over [traces[i,k],ε] =>
    δ[k,Expr.integer c.val] * (if axis then ε-|traces| else ε)

def divergenceStep (a : Slot Γ (Coeff tests d)) (r u v radialWidth verticalWidth : Slot Γ R0)
    (azimuth : ℤ) : Step Γ (CVec tests) :=
  ∑ᵀ (i) over [a[i,c,p,q],r,u,v,radialWidth,verticalWidth] =>
    let up := monomial u p
    let vq := monomial v q
    let ur := monomialDerivative u radialWidth p
    let vz := monomialDerivative v verticalWidth q
    let realPart := δ[c,0]*(r*ur+up)*vq + δ[c,2]*r*up*vz
    let imagPart := Expr.toReal (δ[c,1] * Expr.integer azimuth)*up*vq
    a * Expr.pair realPart imagPart

def zeroMargin (v : Slot Γ (CVec tests)) (ε : Slot Γ R0) : Step Γ (Vec tests) :=
  ∑ᵀ (i) over [v[i],ε] => ε-|v|

/-- The value and the two derivatives in the solenoidal condition all use the
same polynomial. The factor p (or q) kills the derivative of a constant. -/
def fieldChecks (tests d : Nat) (azimuth : ℤ) (axisCell : Bool) :
    TensorMap (Inputs tests d) [R0,R0,R0,R0,Vec tests,Vec tests,Vec tests] :=
  tensorMap [a,lo,hi,bottom,top,ε,r,z,_v] =>
    letTensor radialLo : R0 := ∑ᵀ over [lo,ε] => if axisCell then ε-|lo| else lo;
    letTensor radialWidth : R0 := ∑ᵀ over [lo,hi] => hi-lo;
    letTensor verticalLo : R0 := ∑ᵀ over [bottom,ε] => bottom+ε;
    letTensor verticalWidth : R0 := ∑ᵀ over [bottom,top] => top-bottom;
    letTensor u : R0 := ∑ᵀ over [r,lo,hi] => (2*r-lo-hi)/(hi-lo);
    letTensor v : R0 := ∑ᵀ over [z,bottom,top] => (2*z-bottom-top)/(top-bottom);
    letTensor div : CVec tests := divergenceStep a r u v radialWidth verticalWidth azimuth;
    letTensor divZero : Vec tests := zeroMargin div ε;
    letTensor traces : CMat tests 2 := axisTraces a v;
    letTensor radialTrace : Vec tests := axisMargin traces ε axisCell 0;
    letTensor angularTrace : Vec tests := axisMargin traces ε axisCell 1;
    yieldTensors [radialLo,radialWidth,verticalLo,verticalWidth,divZero,radialTrace,angularTrace]

def gramMargin (tests : ℕ) : TensorMap [CMat tests tests,CVec tests] [R0] :=
  tensorMap [g,v] =>
    letTensor form : R0 := ∑ᵀ over [v[i] as x,g[i,j],v[j] as y] =>
      (Expr.pair x.re (-x.im) * g * y).re;
    letTensor sq : R0 := ∑ᵀ over [v[i]] => v.re^2 + v.im^2;
    letTensor margin : R0 := ∑ᵀ over [form,sq] => form + |1-sq|;
    yieldTensors [margin]

/-- On a unit vector the extra term vanishes, so strict positivity tests the
Hermitian Gram form in every direction. For a zero-dimensional block it is 1. -/
def gramCheck (tests d : Nat) : TensorMap (Inputs tests d) [R0] :=
  let args : TensorMap (Inputs tests d) [Coeff tests d,R0,R0,R0,R0] :=
    tensorMap [a,lo,hi,bottom,top,_ε,_r,_z,_v] => yieldTensors [a,lo,hi,bottom,top]
  let vec : TensorMap (Inputs tests d) [CVec tests] :=
    tensorMap [_a,_lo,_hi,_bottom,_top,_ε,_r,_z,v] => yieldTensors [v]
  pipeMaps (pairMaps (pipeMaps args (testBlockMatrix tests d d)) vec) (gramMargin tests)

/-- One coefficient witness for the cell geometry, the pointwise row conditions
and the positive-definite test block. The physical point and complex test
vector are universally quantified. The azimuth is the paper's signed mι₁. -/
def certificate (tests d : Nat) (azimuth : ℤ) (axisCell : Bool) :
    Certificate (Data tests d) (Tests tests) where
  premise := ⟨[[]],tensorMap [_w,ε,_r,_z,_v] => yieldTensors [ε]⟩
  conclusion := ⟨[[],[],[],[],[tests],[tests],[tests],[]],
    pipeMaps (unpack tests d) (pairMaps (fieldChecks tests d azimuth axisCell) (gramCheck tests d))⟩

end AlpogeBuckmaster.Translation.CellRows
