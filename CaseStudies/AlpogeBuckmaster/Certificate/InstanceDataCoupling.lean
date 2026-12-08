import Certificate.InstanceData
import Certificate.InstanceDataPins
import Certificate.InstanceDataWeightTables
import Certificate.AppendBlock

namespace AlpogeBuckmaster.Translation.InstanceData
open NumericalCertificates ComplexNode
open RowActuators (Layout)
open private pull from Certificate.AppendBlock

abbrev CoupledData (s : Layout n) (width : ℕ) := AppendBlock.Data (ShapeCandidate.Data s).shape.head! width

def weightInput (s : Layout n) (width : ℕ) : TensorMap [CoupledData s width] [CVec width] :=
  tensorMap [w] =>
    letTensor table : CVec width := WeightEnclosure.complexSlice w (ShapeCandidate.Data s).shape.head!;
    yieldTensors [table]

def weightArgs (s : Layout n) (width : ℕ) :
    TensorMap (CoupledData s width :: ShapeCandidate.Tests s) [CVec width,R0] :=
  let keep : TensorMap (CoupledData s width :: ShapeCandidate.Tests s) [CoupledData s width] :=
    .ret (.cons .here .nil)
  (keep.pipeMaps (weightInput s width)).pairMaps (.ret (.cons (.next .here) .nil))

def modeCoercivityArgs (s : Layout n) (width : ℕ) :
    TensorMap (CoupledData s width :: ShapeCandidate.Tests s) [ScalarWitness,R0,CVec width,R0] :=
  let cell := AppendBlock.baseArgs (ShapeCandidate.Data s).shape.head! width (ShapeCandidate.Tests s)
  (cell.pipeMaps (CellConstants.weightArgs s)).pairMaps (weightArgs s width)

def modeCoercivityCheck (s : Layout n) (tables : WeightTableLayout width c s.rowShift.shift.chart.parameters nE nM) :
    Region (CoupledData s width) (ShapeCandidate.Tests s) :=
  ⟨[[]], (modeCoercivityArgs s width).pipeMaps (tensorMap [scalars,ε,weights,_slack] =>
    letTensor a : R0 := readField scalars .cMu;
    letTensor b : R0 := CellRows.endpoint weights tables.weights.cMu;
    letTensor margin : R0 := ∑ᵀ over [a,b,ε] => ε - |a-b|;
    yieldTensors [margin])⟩

/-- Append the weight tables to the cell candidate, testing the pins and
the equality of the two mode coercivity entries on the same vector. -/
def coupledCertificate (s : Layout n) (tables : WeightTableLayout width c s.rowShift.shift.chart.parameters nE nM)
    (m : ModeLayout s.rowShift.shift.chart.parameters nE nM)
    (pins : InstanceDataPins.Layout (ShapeCandidate.Data s) s.rowShift.shift.chart.parameters n) :
    Certificate (CoupledData s width) (ShapeCandidate.Tests s) :=
  let cell := AppendBlock.baseArgs (ShapeCandidate.Data s).shape.head! width (ShapeCandidate.Tests s)
  let core := certificate s m
  ⟨pull cell core.premise,
    (pull cell core.conclusion).inter
      ((pull (cell.pipeMaps (modeArgs s)) (InstanceDataPins.certificate pins).conclusion).inter
        ((pull (weightArgs s width) (weightTableCertificate tables).conclusion).inter
          (modeCoercivityCheck s tables)))⟩

end AlpogeBuckmaster.Translation.InstanceData
