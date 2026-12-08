import Certificate.FrozenEnclosure

namespace AlpogeBuckmaster.Translation.FarFieldStrain

open NumericalCertificates RealNode
open ShiftEnclosure (positions referenceField)
open FrozenEnclosure (signedDifference)

/-- A one-sided directional secant bound at the base point. -/
def secant : TensorMap [R0, R0, Vec 3, Vec 3, Vec 3, Vec 3, R0] [R0] :=
  tensorMap [bound, ε, f, g, y, yh, len] =>
    letTensor signed : R0 := signedDifference f g y yh;
    letTensor margin : R0 := ∑ᵀ over [bound, len, signed, ε] => bound * len^2 - signed + ε;
    yieldTensors [margin]

abbrev ReferenceInputs (s : ShiftEnclosure.Layout) :=
  [ShiftEnclosure.Data s, R0, R0, R0, Vec 3, Vec 3]

private def referencePoints (s : ShiftEnclosure.Layout) :
    TensorMap (ReferenceInputs s) [ShiftEnclosure.Data s, R0, R0, R0, Vec 3, Vec 3, R0] :=
  let keep : TensorMap (ReferenceInputs s) [ShiftEnclosure.Data s, R0, R0, R0] :=
    tensorMap [w, a, ε, σ, _y, _seed] => yieldTensors [w, a, ε, σ]
  let query : TensorMap (ReferenceInputs s) (ShiftEnclosure.Data s :: ShiftEnclosure.Tests s) :=
    tensorMap [w, _a, ε, σ, y, seed] =>
      letTensor q : Vec s.chart.parameters := ∑ᵀ (i) over [] => 0;
      yieldTensors [w, ε, q, σ, y, seed]
  keep.pairMaps (query.pipeMaps (positions s))

private def referenceSamples (s : ShiftEnclosure.Layout) :
    TensorMap [ShiftEnclosure.Data s, R0, R0, R0, Vec 3, Vec 3, R0]
      [R0, R0, Vec 3, Vec 3, Vec 3, Vec 3, R0] :=
  let headers : TensorMap [ShiftEnclosure.Data s, R0, R0, R0, Vec 3, Vec 3, R0] [R0, R0] :=
    tensorMap [_w, a, ε, _σ, _y, _yh, _len] => yieldTensors [a, ε]
  let left : TensorMap [ShiftEnclosure.Data s, R0, R0, R0, Vec 3, Vec 3, R0]
      [ShiftEnclosure.Data s, Vec s.chart.parameters, R0, Vec 3] :=
    tensorMap [w, _a, _ε, σ, y, _yh, _len] =>
      letTensor q : Vec s.chart.parameters := ∑ᵀ (i) over [] => 0;
      yieldTensors [w, q, σ, y]
  let right : TensorMap [ShiftEnclosure.Data s, R0, R0, R0, Vec 3, Vec 3, R0]
      [ShiftEnclosure.Data s, Vec s.chart.parameters, R0, Vec 3] :=
    tensorMap [w, _a, _ε, σ, _y, yh, _len] =>
      letTensor q : Vec s.chart.parameters := ∑ᵀ (i) over [] => 0;
      yieldTensors [w, q, σ, yh]
  let points : TensorMap [ShiftEnclosure.Data s, R0, R0, R0, Vec 3, Vec 3, R0] [Vec 3, Vec 3, R0] :=
    tensorMap [_w, _a, _ε, _σ, y, yh, len] => yieldTensors [y, yh, len]
  headers.pairMaps ((left.pipeMaps (referenceField s)).pairMaps ((right.pipeMaps (referenceField s)).pairMaps points))

/-- Test the supplied bound at the base point, with both field values and the step
computed from the same decoded reference. -/
def referenceSecants (s : ShiftEnclosure.Layout) : TensorMap (ReferenceInputs s) [R0] :=
  (referencePoints s).pipeMaps ((referenceSamples s).pipeMaps secant)

end AlpogeBuckmaster.Translation.FarFieldStrain
