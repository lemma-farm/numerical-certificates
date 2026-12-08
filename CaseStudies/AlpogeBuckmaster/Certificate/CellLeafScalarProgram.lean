import Certificate.CellLeafMargins
import Certificate.CellLeafMatrix
import Certificate.CellLeafQuery

namespace AlpogeBuckmaster.Translation.CellLeaf
open NumericalCertificates RealNode TensorMap

abbrev MarginInputs (P : TensorTy) (k : ℕ) := [P, Vec k, R0, R0, R0]

def resolvedFloors (s : Layout P n) (K : Fin n) (i : (s.mesh.cells K).resolved) :
    TensorMap [P] [Vec 5] :=
  s.floors K ⟨WeightEnclosure.labelRepresentative i.1, Finset.mem_image_of_mem _ i.2⟩

private def withSlack (a : TensorMap [P] [Q]) : TensorMap [P,R0] [Q,R0] :=
  let w : TensorMap [P,R0] [P] := tensorMap [w,_ε] => yieldTensors [w]
  let ε : TensorMap [P,R0] [R0] := tensorMap [_w,ε] => yieldTensors [ε]
  (w.pipeMaps a).pairMaps ε

/-- Check the floors and Hermitian coefficients from the same packed cell data. -/
def scalarStaticProgram (s : Layout P n) (K : Fin n) (i : (s.mesh.cells K).resolved) :
    TensorMap [P,R0] [R0,R0,⟨.real,[12,12,(s.field K i).dr+1,(s.field K i).dz+1]⟩] :=
  ((withSlack (resolvedFloors s K i)).pipeMaps floorSigns).pairMaps
    ((withSlack (s.field K i).coefficients).pipeMaps
      (hermitian (s.field K i).dr (s.field K i).dz))

private def readScalar (row : Slot Γ (Vec m)) (index : Fin m) : Step Γ R0 :=
  ∑ᵀ over [row[j] as x] => δ[j,.integer index.val] * x

/-- The scalar endpoints for the charge replay come from the same wall row as the cell query. -/
def wallsAsScalars (walls : TensorMap [P] [Vec 4]) : TensorMap [P] [R0,R0,R0,R0] :=
  walls.pipeMaps (tensorMap [wall] =>
    letTensor rLo : R0 := readScalar wall 0;
    letTensor rHi : R0 := readScalar wall 1;
    letTensor zLo : R0 := readScalar wall 2;
    letTensor zHi : R0 := readScalar wall 3;
    yieldTensors [rLo,rHi,zLo,zHi])

private def prepareMargins : TensorMap [Vec 5,Vec 2,Vec 4,R0] [R0,R0,R0,R0,R0,R0,R0,R0] :=
  tensorMap [f,c,ch,ε] =>
    letTensor hessFloor : R0 := readScalar f 0;
    letTensor curlHessFloor : R0 := readScalar f 1;
    letTensor hess : R0 := readScalar c 0;
    letTensor curlHess : R0 := readScalar c 1;
    letTensor product : R0 := readScalar ch 1;
    letTensor gradient : R0 := readScalar ch 2;
    letTensor length : R0 := readScalar ch 3;
    yieldTensors [hessFloor,curlHessFloor,hess,curlHess,product,gradient,length,ε]

private def physicalPoint (walls : TensorMap [P] [Vec 4]) :
    TensorMap (MarginInputs P k) [R0,R0] :=
  let seeds : TensorMap (MarginInputs P k) [P,R0,R0] :=
    tensorMap [w,_q,u,v,_ε] => yieldTensors [w,u,v]
  let point : TensorMap [R0,R0,R0] [R0,R0] :=
    tensorMap [r,z,_rHat] => yieldTensors [r,z]
  (seeds.pipeMaps (CellLeafQuery.query walls)).pipeMaps point

/-- Evaluate the scalar floor and charge margins at the shared clipped cell point.
The coefficient row contains Hessian and curl-Hessian coefficients. The charge
row contains curl, product, gradient, and length, in that order. -/
def scalarProgram (s : Layout P n) (K : Fin n) (i : (s.mesh.cells K).resolved)
    (walls : TensorMap [P] [Vec 4]) (coefficients : TensorMap [P,Vec k,R0,R0] [Vec 2])
    (charges : TensorMap [P,R0,R0] [Vec 4]) :
    TensorMap (MarginInputs P k) [R0,R0,R0,R0,R0] :=
  let witness : TensorMap (MarginInputs P k) [P] :=
    tensorMap [w,_q,_u,_v,_ε] => yieldTensors [w]
  let parameters : TensorMap (MarginInputs P k) [P,Vec k] :=
    tensorMap [w,q,_u,_v,_ε] => yieldTensors [w,q]
  let slack : TensorMap (MarginInputs P k) [R0] :=
    tensorMap [_w,_q,_u,_v,ε] => yieldTensors [ε]
  let point := physicalPoint walls
  let floor := witness.pipeMaps (resolvedFloors s K i)
  let coef := (parameters.pairMaps point).pipeMaps coefficients
  let charge := (witness.pairMaps point).pipeMaps charges
  ((((floor.pairMaps coef).pairMaps charge).pairMaps slack).pipeMaps prepareMargins).pipeMaps margins

end AlpogeBuckmaster.Translation.CellLeaf
