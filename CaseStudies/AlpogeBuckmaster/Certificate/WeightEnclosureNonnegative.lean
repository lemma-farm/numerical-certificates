import Certificate.WeightEnclosure

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode Splines ComplexNode
open TensorMap (pipeMaps pairMaps)

private def maxR (a b : Expr V .real) := (a+b+|a-b|)/2

abbrev HalfTests (nt nx : ℕ) := [Vec (nt+1),Vec (nx+1),R0,R0,R0]
abbrev SignTests := [R0,R0,R0]

def unitQuery (nt nx dt dx : ℕ) :
    TensorMap (Coeffs nt nx dt dx :: HalfTests nt nx) [Coeffs nt nx dt dx,Vec (nt+1),Vec (nx+1),R0,R0] :=
  tensorMap [c,t,x,_ε,u,v] => yieldTensors [c,t,x,u,v]

def unitExclusion (nt nx dt dx : ℕ) :
    TensorMap (Coeffs nt nx dt dx :: HalfTests nt nx) [R0,R0] :=
  tensorMap [_c,_t,_x,ε,u,v] =>
    letTensor outside : R0 := ∑ᵀ over [u,v] => maxR (maxR (-u) (u-1)) (maxR (-v) (v-1));
    yieldTensors [outside,ε]

def nonnegativeRows (nt nx : ℕ) :
    TensorMap [CMat nt nx,R0,R0] [Mat nt nx] :=
  tensorMap [values,outside,ε] =>
    letTensor margins : Mat nt nx := ∑ᵀ (i,j) over [values[i,j] as z,outside,ε] =>
      maxR outside (z.re+ε);
    yieldTensors [margins]

/-- On the closed chart square the real values of every cell must be
nonnegative. Positive slack handles exact zeros on either boundary. -/
def halfNonnegative (nt nx dt dx : ℕ) : Region (Coeffs nt nx dt dx) (HalfTests nt nx) :=
  let cells := pipeMaps (unitQuery nt nx dt dx) (evalCells nt nx dt dx)
  ⟨[[nt,nx]], pipeMaps (pairMaps cells (unitExclusion nt nx dt dx)) (nonnegativeRows nt nx)⟩

abbrev ScalarInputs (s : ScalarBlock width) :=
  Vec (s.radial+1) :: JoinedScalar.Test s.radial s.upper s.lower s.radialDegree s.upperDegree s.lowerDegree

def scalarSignArgs (s : ScalarBlock width) :
    TensorMap (CVec width :: SignTests) (ScalarInputs s ++ [R0,R0]) :=
  let raw : TensorMap (CVec width :: SignTests) [CVec width,R0] :=
    tensorMap [w,ε,_u,_v] => yieldTensors [w,ε]
  let uv : TensorMap (CVec width :: SignTests) [R0,R0] :=
    tensorMap [_w,_ε,u,v] => yieldTensors [u,v]
  let table := (scalarArgs s).pipeMaps
    (JoinedScalar.unpack s.radial s.upper s.lower s.radialDegree s.upperDegree s.lowerDegree)
  pairMaps (pipeMaps raw table) uv

def scalarSignUpper (s : ScalarBlock width) : Region (CVec width) SignTests :=
  let args : TensorMap (ScalarInputs s ++ [R0,R0])
      (Coeffs s.radial s.upper s.radialDegree s.upperDegree :: HalfTests s.radial s.upper) :=
    tensorMap [t,x,_xl,u,_l,ε,a,b] => yieldTensors [u,t,x,ε,a,b]
  let r := halfNonnegative s.radial s.upper s.radialDegree s.upperDegree
  ⟨r.shapes,(scalarSignArgs s).pipeMaps (args.pipeMaps r.residuals)⟩

def scalarSignLower (s : ScalarBlock width) : Region (CVec width) SignTests :=
  let args : TensorMap (ScalarInputs s ++ [R0,R0])
      (Coeffs s.radial s.lower s.radialDegree s.lowerDegree :: HalfTests s.radial s.lower) :=
    tensorMap [t,_xu,x,_u,l,ε,a,b] => yieldTensors [l,t,x,ε,a,b]
  let r := halfNonnegative s.radial s.lower s.radialDegree s.lowerDegree
  ⟨r.shapes,(scalarSignArgs s).pipeMaps (args.pipeMaps r.residuals)⟩

def scalarSignCheck (s : ScalarBlock width) : Region (CVec width) SignTests :=
  (scalarSignUpper s).inter (scalarSignLower s)

end AlpogeBuckmaster.Translation.WeightEnclosure
