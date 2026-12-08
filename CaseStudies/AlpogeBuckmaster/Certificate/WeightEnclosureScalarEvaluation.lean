import Certificate.ChartBoundPoint
import Certificate.ChartStepLookup
import Certificate.WeightEnclosureNonnegative
import Certificate.JetSelected

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode Splines

/-- Evaluate every polynomial at the same chart point before reading the
matrix entry chosen by the spline's knot selector. -/
def polynomialValues (nt nx dt dx : ℕ) :
    TensorMap [Coeffs nt nx dt dx,R0,R0] [Mat nt nx] :=
  tensorMap [coef,t,x] =>
    letTensor out : Mat nt nx :=
      ∑ᵀ (i,j) over [coef[i,j,p,q] as z,t,x] =>
        z.re * t ^ NatExpr.ofInt p * x ^ NatExpr.ofInt q;
    yieldTensors [out]

def scalarHalf (nt nx dt dx : ℕ) :
    TensorMap [Vec (nt+1),Vec (nx+1),Coeffs nt nx dt dx,R0,R0] [R0] :=
  let basis : TensorMap [Vec (nt+1),Vec (nx+1),Coeffs nt nx dt dx,R0,R0] _ :=
    tensorMap [_t,_x,c,u,v] => yieldTensors [c,u,v]
  let knots : TensorMap [Vec (nt+1),Vec (nx+1),Coeffs nt nx dt dx,R0,R0] _ :=
    tensorMap [t,x,_c,_u,_v] => yieldTensors [t,x]
  let point : TensorMap [Vec (nt+1),Vec (nx+1),Coeffs nt nx dt dx,R0,R0] _ :=
    tensorMap [_t,_x,_c,u,v] => yieldTensors [u,v]
  (knots.pairMaps ((basis.pipeMaps (polynomialValues nt nx dt dx)).pairMaps point)).pipeMaps
    (stepLookup nt nx)

def scalarHalfValue (decay : ℕ) (z t up down : Expr V .real) : Expr V .real :=
  let mask := JetSpline.nonnegativeSide z
  (1-t)^decay*(mask*up+(1-mask)*down)

def combineScalarHalves (decay : ℕ) : TensorMap [R0,R0,R0,R0] [R0] :=
  tensorMap [z,t,up,down] =>
    letTensor out : R0 := ∑ᵀ over [z,t,up,down] =>
      scalarHalfValue decay z t up down;
    yieldTensors [out]

/-- Read one joined scalar from its original coefficient block at a
Cartesian query, on the upper side at the plane and at the origin. -/
def chartScalarInput (length : Fin width) (b : ScalarBlock width) (decay : ℕ) :
    TensorMap [CVec width,Vec 3] [R0] :=
  let packed : TensorMap [CVec width,Vec 3] [CVec width,R0] :=
    tensorMap [w,_y] =>
      letTensor zero : R0 := ∑ᵀ over [] => 0;
      yieldTensors [w,zero]
  let tables := packed.pipeMaps ((scalarArgs b).pipeMaps
    (JoinedScalar.unpack b.radial b.upper b.lower b.radialDegree b.upperDegree b.lowerDegree))
  let q := tables.pairMaps (boundCoordinates length length)
  let upper : TensorMap (ScalarInputs b ++ [R0,R0,R0,R0,R0,R0]) _ :=
    tensorMap [t,x,_xl,u,_l,_ε,_r,_z,v,w,_negX,_o] => yieldTensors [t,x,u,v,w]
  let lower : TensorMap (ScalarInputs b ++ [R0,R0,R0,R0,R0,R0]) _ :=
    tensorMap [t,_xu,x,_u,l,_ε,_r,_z,v,_x,w,_o] => yieldTensors [t,x,l,v,w]
  let point : TensorMap (ScalarInputs b ++ [R0,R0,R0,R0,R0,R0]) _ :=
    tensorMap [_t,_xu,_xl,_u,_l,_ε,_r,z,v,_x,_negX,_o] => yieldTensors [z,v]
  q.pipeMaps ((point.pairMaps ((upper.pipeMaps (scalarHalf b.radial b.upper b.radialDegree b.upperDegree)).pairMaps
    (lower.pipeMaps (scalarHalf b.radial b.lower b.radialDegree b.lowerDegree)))).pipeMaps
    (combineScalarHalves decay))

end AlpogeBuckmaster.Translation.WeightEnclosure
