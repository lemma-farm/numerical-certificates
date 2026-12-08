import Certificate.EntryChargeData
import Certificate.EntryChargeDataField
import Certificate.CellLeafScalarProgram

namespace AlpogeBuckmaster.Translation.EntryChargeData
open NumericalCertificates RealNode
open private readScalar from Certificate.CellLeafScalarProgram

private def cornerScalar (a : Slot Γ (CornerTable classes)) (row : Fin classes)
    (field : Fin 7) (corner : Fin 4) : Step Γ R0 :=
  ∑ᵀ over [a[i,j,h] as x] =>
    δ[i,.integer row.val] * δ[j,.integer field.val] * δ[h,.integer corner.val] * x

private def boundInputs (row : Fin classes) (field : Fin 7) (corner : Fin 4) :
    TensorMap [CornerTable classes, Vec classes, R0, R0] [R0,R0,R0,R0,R0] :=
  tensorMap [a,s,c,ε] =>
    letTensor value : R0 := cornerScalar a row field corner;
    letTensor length : R0 := cornerScalar a row 3 corner;
    letTensor stretch : R0 := readScalar s row;
    yieldTensors [c,value,length,stretch,ε]

private def modeInputs (row : Fin (modes+1)) (corner : Fin 4) :
    TensorMap [CornerTable (modes+1), R0] [R0,R0,R0,R0,R0] :=
  tensorMap [a,ε] =>
    letTensor length : R0 := cornerScalar a row 3 corner;
    letTensor defaultLength : R0 := cornerScalar a 0 3 corner;
    letTensor product : R0 := cornerScalar a row 1 corner;
    letTensor gradient : R0 := cornerScalar a row 2 corner;
    yieldTensors [length,defaultLength,product,gradient,ε]

private def appendSlack (data : TensorMap [P] outputs) : TensorMap [P,R0] (outputs ++ [R0]) :=
  (dataInput.pipeMaps data).pairMaps slackInput
where
  dataInput : TensorMap [P,R0] [P] := tensorMap [w,_ε] => yieldTensors [w]
  slackInput : TensorMap [P,R0] [R0] := tensorMap [_w,ε] => yieldTensors [ε]

def boundRegion (corners : TensorMap [P] [CornerTable classes])
    (stretch : TensorMap [P] [Vec classes]) (cap : TensorMap [P] [R0]) (resolved : Bool)
    (row : Fin classes) (field : Fin 7) (corner : Fin 4) : Region P [R0] :=
  ⟨[[],[],[],[],[]],
    (appendSlack ((corners.pairMaps stretch).pairMaps cap)).pipeMaps
      ((boundInputs row field corner).pipeMaps (boundResiduals resolved))⟩

def modeRegion (corners : TensorMap [P] [CornerTable (modes+1)])
    (row : Fin (modes+1)) (corner : Fin 4) : Region P [R0] :=
  ⟨[[],[],[]],
    (appendSlack corners).pipeMaps ((modeInputs row corner).pipeMaps modeResiduals)⟩

end AlpogeBuckmaster.Translation.EntryChargeData
