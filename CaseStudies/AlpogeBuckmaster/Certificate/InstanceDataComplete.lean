import Certificate.InstanceDataCoupling
import Certificate.WeightEnclosureShape

namespace AlpogeBuckmaster.Translation.InstanceData
open NumericalCertificates ComplexNode WeightEnclosure
open RowActuators (Layout)
open private pull from Certificate.AppendBlock

def weightShapeArgs (s : Layout n) (width : ℕ) :
    TensorMap (CoupledData s width :: ShapeCandidate.Tests s) [CVec width,R0,R0,R0] :=
  let keep : TensorMap (CoupledData s width :: ShapeCandidate.Tests s) [CoupledData s width] :=
    .ret (.cons .here .nil)
  (keep.pipeMaps (weightInput s width)).pairMaps
    (tensorMap [_w,ε,r,z,_v,_q,_σ,_y,_h] => yieldTensors [ε,r,z])

/-- The arbitrary two real row-test coordinates also test the two chart
coordinates in the scalar weight sign conditions. -/
def fullCertificate (s : Layout n) (t : WeightTableLayout width c s.rowShift.shift.chart.parameters nE nM)
    (forms : ShapeLayout t.weights) (m : ModeLayout s.rowShift.shift.chart.parameters nE nM)
    (pins : InstanceDataPins.Layout (ShapeCandidate.Data s) s.rowShift.shift.chart.parameters n) :
    Certificate (CoupledData s width) (ShapeCandidate.Tests s) :=
  let core := coupledCertificate s t m pins
  ⟨core.premise,core.conclusion.inter
    (pull (weightShapeArgs s width) (fullWeightCertificate t.weights forms).conclusion)⟩

end AlpogeBuckmaster.Translation.InstanceData
