import Certificate.PairSurrogatePolynomial
import Certificate.CellLeafQuery
import Certificate.FarField

namespace AlpogeBuckmaster.Translation.PairSurrogate.Native

open NumericalCertificates RealNode ComplexNode

abbrev Tests := [R0,R0,R0,R0]

def base (P : TensorTy) : TensorMap (P :: Tests) [P] :=
  tensorMap [data,_u,_v,_q,_ε] => yieldTensors [data]

def scalarInputs (P : TensorTy) : TensorMap (P :: Tests) [R0,R0] :=
  tensorMap [_data,q,r,_step,_ε] => yieldTensors [q,r]

def roundoff (P : TensorTy) : TensorMap (P :: Tests) [R0] :=
  tensorMap [_data,_u,_v,_q,ε] => yieldTensors [ε]

def premise (P : TensorTy) : Region P Tests :=
  ⟨[[],[]], tensorMap [_data,_u,_v,q,ε] => yieldTensors [ε,q]⟩

def query (walls : TensorMap [P] [Vec 4]) : TensorMap (P :: Tests) [R0,R0] :=
  ((base P).pairMaps (scalarInputs P)).pipeMaps ((CellLeafQuery.query walls).pipeMaps
    (tensorMap [r,z,_rhat] => yieldTensors [r,z]))

def step (radius : TensorMap [P] [R0]) : TensorMap (P :: Tests) [R0] :=
  let q : TensorMap (P :: Tests) [R0] := tensorMap [_data,_u,_v,q,_ε] => yieldTensors [q]
  (((base P).pipeMaps radius).pairMaps q).pipeMaps
    (tensorMap [radius,q] =>
      letTensor h : R0 := ∑ᵀ over [radius,q] => radius*(q/(1+q));
      yieldTensors [h])

def position : TensorMap [R0,R0] [R0,Vec 3] :=
  let zero : TensorMap [R0,R0] [R0] :=
    tensorMap [_r,_z] =>
      letTensor t : R0 := ∑ᵀ over [] => 0;
      yieldTensors [t]
  let plane : TensorMap [R0,R0] [R0,R0] := tensorMap [r,z] => yieldTensors [r,z]
  zero.pairMaps ((zero.pairMaps plane).pipeMaps (FarField.planePointMap R0))

def point (field : TensorMap [P] [Q]) (walls : TensorMap [P] [Vec 4])
    (radius : TensorMap [P] [R0]) : TensorMap (P :: Tests) [Q,R0,Vec 3,R0] :=
  (((base P).pipeMaps field).pairMaps ((query walls).pipeMaps position)).pairMaps (step radius)

def source (target : TensorMap [P] [PolynomialCoefficients 9 d])
    (envelope : TensorMap [P] [PolynomialCoefficients 1 e])
    (walls : TensorMap [P] [Vec 4]) (radius curvature : TensorMap [P] [R0]) :
    TensorMap (P :: Tests) [PolynomialCoefficients 9 d,PolynomialCoefficients 1 e,R0,R0,R0,R0,R0] :=
  (((base P).pipeMaps target).pairMaps ((base P).pipeMaps envelope)).pairMaps
    ((query walls).pairMaps (((step radius).pairMaps ((base P).pipeMaps curvature)).pairMaps (roundoff P)))

/-- The same tensor supplies the physical modal field, target and envelope,
while the free queries range over the closed rectangle and the open step interval. -/
def row (velocity : TensorMap [Q,R0,Vec 3] [CVec 3]) (field : TensorMap [P] [Q])
    (target : TensorMap [P] [PolynomialCoefficients 9 d])
    (envelope : TensorMap [P] [PolynomialCoefficients 1 e]) (walls : TensorMap [P] [Vec 4])
    (radius curvature : TensorMap [P] [R0]) : Region P Tests :=
  secantRow velocity (point field walls radius) (polynomialAllowance d e (source target envelope walls radius curvature))

/-- A passing candidate projects to every row on the common inputs. -/
def certificate (tests : List (Region P Tests)) : Certificate P Tests where
  premise := premise P
  conclusion := tests.foldr Region.inter ⟨[],.ret .nil⟩

end AlpogeBuckmaster.Translation.PairSurrogate.Native
