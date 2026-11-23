import Certificate.Offset
import Certificate.ShiftEnclosure

namespace AlpogeBuckmaster.Translation.ShapeValues
open NumericalCertificates RealNode

abbrev shiftWidth (s : ShiftEnclosure.Layout) := (ShiftEnclosure.Data s).shape.head!
abbrev Data (s : ShiftEnclosure.Layout) := Vec (shiftWidth s + 1 + s.chart.parameters)
abbrev Tests (s : ShiftEnclosure.Layout) := ShiftEnclosure.Tests s

def shiftView (s : ShiftEnclosure.Layout) (w : Slot Γ (Data s)) : Step Γ (ShiftEnclosure.Data s) :=
  ShiftEnclosure.slice w 0

def shiftArgs (s : ShiftEnclosure.Layout) :
    TensorMap (Data s :: Tests s) (ShiftEnclosure.Data s :: Tests s) :=
  tensorMap [w,ε,z,σ,y,h] =>
    letTensor shift : ShiftEnclosure.Data s := shiftView s w;
    yieldTensors [shift,ε,z,σ,y,h]

/-- The frequency is the first output of the offset's affine evaluator. -/
def frequency (s : ShiftEnclosure.Layout) : TensorMap [Data s, Vec s.chart.parameters] [R0] :=
  let args : TensorMap [Data s, Vec s.chart.parameters]
      [Vec s.chart.parameters, R0, Vec s.chart.parameters, Vec s.chart.parameters,
        Mat s.chart.parameters s.chart.parameters] :=
    tensorMap [w,q] =>
      letTensor centre : R0 := ShiftEnclosure.readAt w (shiftWidth s);
      letTensor tangent : Vec s.chart.parameters := ShiftEnclosure.slice w (shiftWidth s + 1);
      letTensor m : Vec s.chart.parameters := ∑ᵀ (i) over [] => 0;
      letTensor tm : Mat s.chart.parameters s.chart.parameters := ∑ᵀ (i,j) over [] => 0;
      yieldTensors [q,centre,tangent,m,tm]
  args.pipeMaps ((Offset.affine s.chart.parameters).pipeMaps (tensorMap [f,_m] => yieldTensors [f]))

def projectedArgs (s : ShiftEnclosure.Layout) : TensorMap (Data s :: Tests s) [Data s, Vec s.chart.parameters] :=
  let keep : TensorMap (Data s :: Tests s) [Data s] :=
    tensorMap [w,_ε,_z,_σ,_y,_h] => yieldTensors [w]
  let seed : TensorMap (Data s :: Tests s) [ShiftEnclosure.Data s, Vec s.chart.parameters] :=
    tensorMap [w,_ε,z,_σ,_y,_h] =>
      letTensor shift : ShiftEnclosure.Data s := shiftView s w;
      yieldTensors [shift,z]
  keep.pairMaps (seed.pipeMaps (ShiftEnclosure.projectSeed s))

/-- The strict frequency residual has no slack. The test seed and shift
certificate use the same projection of the packed parameter data. -/
def certificate (s : ShiftEnclosure.Layout) : Certificate (Data s) (Tests s) where
  premise := ⟨[[]], tensorMap [_w,ε,_z,_σ,_y,_h] => yieldTensors [ε]⟩
  conclusion :=
    let shift := (ShiftEnclosure.certificate s).conclusion
    Region.inter ⟨shift.shapes, (shiftArgs s).pipeMaps shift.residuals⟩
      ⟨[[]], (projectedArgs s).pipeMaps (frequency s)⟩

end AlpogeBuckmaster.Translation.ShapeValues
