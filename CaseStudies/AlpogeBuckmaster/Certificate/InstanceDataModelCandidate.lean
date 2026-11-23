import Certificate.GivenCandidate
import Certificate.InstanceDataModel

namespace AlpogeBuckmaster.Translation.ModelCandidate
open NumericalCertificates
open private pull from Certificate.AppendBlock

structure Layout (n : ℕ) where
  base : RowActuators.Layout n
  model : InstanceModel.Layout n

abbrev baseWidth (s : Layout n) := (GivenCandidate.Data s.base).shape.head!
abbrev modelWidth (s : Layout n) := (InstanceModel.Data s.model).shape.head!
abbrev Data (s : Layout n) := AppendBlock.Data (baseWidth s) (modelWidth s)
abbrev Tests (s : Layout n) := GivenCandidate.Tests s.base

def modelInput (s : Layout n) : TensorMap [Data s] [InstanceModel.Data s.model] :=
  tensorMap [w] =>
    letTensor data : InstanceModel.Data s.model :=
      ∑ᵀ (i) over [w[j] as z] => δ[j,.integer (baseWidth s)+i] * z;
    yieldTensors [data]

def modelArgs (s : Layout n) : TensorMap (Data s :: Tests s) [InstanceModel.Data s.model,R0] :=
  let keep : TensorMap (Data s :: Tests s) [Data s] := .ret (.cons .here .nil)
  (keep.pipeMaps (modelInput s)).pairMaps (.ret (.cons (.next .here) .nil))

def inversePeriodArgs (s : Layout n) : TensorMap (Data s :: Tests s) [R0] :=
  let t := s.base.rowShift.shift
  let base := AppendBlock.baseArgs (baseWidth s) (modelWidth s) (Tests s)
  let cell := AppendBlock.baseArgs (GivenCandidate.cellWidth s.base) (GivenCandidate.scaledWidth s.base) (Tests s)
  (base.pipeMaps cell).pipeMaps ((ShapeCandidate.shapeArgs s.base).pipeMaps
    ((ShapeValues.projectedArgs t).pipeMaps (ShapeValues.frequency t)))

/-- The model polynomials share the given-field candidate. Each period
tolerance is tested at the same projected parameter as the given-field frequency. -/
def certificate (s : Layout n) : Certificate (Data s) (Tests s) :=
  let b := GivenCandidate.certificate s.base
  let base := AppendBlock.baseArgs (baseWidth s) (modelWidth s) (Tests s)
  let checks := (InstanceModel.certificate s.model).conclusion
  ⟨pull base b.premise, (pull base b.conclusion).inter ((pull (modelArgs s) checks).inter
    ⟨[[n]], ((modelArgs s).pairMaps (inversePeriodArgs s)).pipeMaps (InstanceModel.periodCheck s.model)⟩)⟩

end AlpogeBuckmaster.Translation.ModelCandidate
