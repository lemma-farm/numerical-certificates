import Certificate.ActuatorSupport
import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.ActuatorEnergy
open NumericalCertificates RealNode

/-- The integration budget charges every squared height against the volume of
the common support ball. -/
def budget (k : ℕ) : TensorMap [Vec k, R0, R0, R0] [R0, R0] :=
  tensorMap [height, radius, bound, ε] =>
    letTensor sumSq : R0 := ∑ᵀ over [height[i] as h] => h ^ 2;
    letTensor sign : R0 := ∑ᵀ over [radius, ε] => radius + ε;
    letTensor margin : R0 := ∑ᵀ over [sumSq, radius, bound, ε] =>
      bound ^ 2 - radius ^ 3 * (Expr.pi * 4 / 3) * sumSq + ε;
    yieldTensors [sign, margin]

/-- The point input is the Cartesian value of an actuator at the tested point. -/
def sample : TensorMap [Vec 3, R0, R0] [R0] :=
  tensorMap [field, height, ε] =>
    letTensor normSq : R0 := ∑ᵀ over [field[i] as v] => v ^ 2;
    letTensor margin : R0 := ∑ᵀ over [normSq, height, ε] => height ^ 2 - normSq + ε;
    yieldTensors [margin]

/-- Read the existing actuator-bound column from the selected shift table. -/
def boundInput (t : ShiftEnclosure.Layout) (shift : TensorMap [P] [ShiftEnclosure.Data t]) :
    TensorMap [P] [R0] :=
  shift.pipeMaps (tensorMap [w] =>
    letTensor b : R0 := ShiftEnclosure.readAt w ScalarField.actuatorBound.column;
    yieldTensors [b])

/-- Read the energy data from the same tensor as the actuator support checks. -/
def budgetCheck (s : ActuatorSupport.Layout P n k) (height : TensorMap [P] [Vec k])
    (bound : TensorMap [P] [R0]) : Region P [R0] :=
  let candidate : TensorMap [P, R0] [P] := tensorMap [w, _ε] => yieldTensors [w]
  let slack : TensorMap [P, R0] [R0] := tensorMap [_w, ε] => yieldTensors [ε]
  ⟨[[], []], (candidate.pipeMaps height).pairMaps
    ((candidate.pipeMaps s.radius).pairMaps ((candidate.pipeMaps bound).pairMaps slack)) |>.pipeMaps (budget k)⟩

/-- Evaluate the checked compact actuator at zero parameters and apply its
sample residual to the cap in the shared energy table. -/
def sampleCheck (s : ActuatorSupport.Layout P n k) (height : TensorMap [P] [Vec k])
    (i : Fin k) : Region P [R0, R0, Vec 3] :=
  let c := s.chart i
  let rs := (s.members i).map ProfileField.CompactMember.rep
  let candidate : TensorMap [P, R0, R0, Vec 3] [P] :=
    tensorMap [w, _ε, _t, _y] => yieldTensors [w]
  let point : TensorMap [P, R0, R0, Vec 3] [Vec c.parameters, R0, Vec 3] :=
    tensorMap [_w, _ε, t, y] =>
      letTensor q : Vec c.parameters := ∑ᵀ (j) over [] => 0;
      yieldTensors [q, t, y]
  let field := ((candidate.pipeMaps (s.field i)).pairMaps point).pipeMaps (ProfileField.evaluate c rs)
  let cap := (candidate.pipeMaps height).pipeMaps (tensorMap [h] =>
    letTensor x : R0 := ShiftEnclosure.readAt h i.val;
    yieldTensors [x])
  let slack : TensorMap [P, R0, R0, Vec 3] [R0] :=
    tensorMap [_w, ε, _t, _y] => yieldTensors [ε]
  ⟨[[]], (field.pairMaps (cap.pairMaps slack)).pipeMaps sample⟩

end AlpogeBuckmaster.Translation.ActuatorEnergy
