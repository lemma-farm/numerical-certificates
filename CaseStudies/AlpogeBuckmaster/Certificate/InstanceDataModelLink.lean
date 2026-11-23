import Certificate.InstanceDataComplete
import Certificate.InstanceDataModelCandidate

namespace AlpogeBuckmaster.Translation.InstanceData.ModelLink
open NumericalCertificates ComplexNode
open private dataMap pull from Certificate.AppendBlock
open private liftRefs inputRefs from NumericalCertificates.DSL

abbrev modelWidth (s : ModelCandidate.Layout n) := (ModelCandidate.Data s).shape.head!
abbrev cellWidth (s : ModelCandidate.Layout n) := (ShapeCandidate.Data s.base).shape.head!
abbrev Data (s : ModelCandidate.Layout n) (width : ℕ) := AppendBlock.Data (modelWidth s) width

/-- Read the original cell prefix and appended weights. The intervening
scaled and model coefficients belong only to the model view. -/
def instanceInput (s : ModelCandidate.Layout n) (width : ℕ) :
    TensorMap [Data s width] [CoupledData s.base width] :=
  tensorMap [w] =>
    letTensor weights : CoupledData s.base width := ∑ᵀ (i) over [w[j] as z] =>
      δ[j, i+(1-ProfileField.before i (cellWidth s) (cellWidth s+width))*
        (.integer (modelWidth s)-.integer (cellWidth s))] * z;
    yieldTensors [weights]

def instanceArgs (s : ModelCandidate.Layout n) (width : ℕ) :
    TensorMap (Data s width :: ModelCandidate.Tests s) (CoupledData s.base width :: ModelCandidate.Tests s) :=
  (dataMap (instanceInput s width) (ModelCandidate.Tests s)).pairMaps
    (.ret (liftRefs _ (inputRefs (ModelCandidate.Tests s))))

/-- All model and instance tests use the same cell prefix and projected
parameters. Only the new weight table occupies an appended block. -/
def certificate (s : ModelCandidate.Layout n)
    (t : WeightTableLayout width c s.base.rowShift.shift.chart.parameters nE nM)
    (forms : WeightEnclosure.ShapeLayout t.weights)
    (m : ModeLayout s.base.rowShift.shift.chart.parameters nE nM)
    (pins : InstanceDataPins.Layout (ShapeCandidate.Data s.base) s.base.rowShift.shift.chart.parameters n) :
    Certificate (Data s width) (ModelCandidate.Tests s) :=
  let a := AppendBlock.baseArgs (modelWidth s) width (ModelCandidate.Tests s)
  let b := instanceArgs s width
  ⟨pull a (ModelCandidate.certificate s).premise,
    (pull a (ModelCandidate.certificate s).conclusion).inter
      (pull b (fullCertificate s.base t forms m pins).conclusion)⟩

end AlpogeBuckmaster.Translation.InstanceData.ModelLink
