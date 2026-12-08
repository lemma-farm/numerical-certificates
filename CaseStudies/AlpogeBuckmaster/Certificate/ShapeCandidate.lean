import Certificate.RowActuators
import Certificate.ShapeValues

namespace AlpogeBuckmaster.Translation.ShapeCandidate
open NumericalCertificates RealNode ComplexNode
open RowActuators (Layout)

abbrev baseWidth (s : Layout n) := (RowActuators.Data s).shape.head!
abbrev Data (s : Layout n) := CVec (baseWidth s + 1 + s.rowShift.shift.chart.parameters)
abbrev Tests (s : Layout n) := RowActuators.Tests s

def baseInput (s : Layout n) : TensorMap [Data s] [RowActuators.Data s] :=
  tensorMap [w] =>
    letTensor base : RowActuators.Data s := RowFamily.takePrefix w;
    yieldTensors [base]

def shiftInput (s : Layout n) : TensorMap [Data s] [ShiftEnclosure.Data s.rowShift.shift] :=
  (baseInput s).pipeMaps ((RowActuators.rowInput s).pipeMaps (tensorMap [w] =>
    letTensor table : ShiftEnclosure.Data s.rowShift.shift := RowShift.shiftView s.rowShift w;
    yieldTensors [table]))

/-- Accept the original shift table and copy the new real frequency
coefficients immediately after it. -/
def pack (s : Layout n) : TensorMap [ShiftEnclosure.Data s.rowShift.shift,Data s]
    [ShapeValues.Data s.rowShift.shift] :=
  tensorMap [shift,w] =>
    letTensor coeff : Vec (1+s.rowShift.shift.chart.parameters) :=
      ∑ᵀ (i) over [w[j] as z] => δ[j,.integer (baseWidth s)+i] * z.re;
    letTensor left : ShapeValues.Data s.rowShift.shift := ∑ᵀ (i) over [shift[j] as z] => δ[j,i] * z;
    letTensor right : ShapeValues.Data s.rowShift.shift :=
      ∑ᵀ (i) over [coeff[j] as z] => δ[i,.integer (ShapeValues.shiftWidth s.rowShift.shift)+j] * z;
    letTensor out : ShapeValues.Data s.rowShift.shift := ∑ᵀ (i) over [left[i] as a,right[i] as b] => a+b;
    yieldTensors [out]

def shapeInput (s : Layout n) : TensorMap [Data s] [ShapeValues.Data s.rowShift.shift] :=
  ((shiftInput s).pairMaps (tensorMap [w] => yieldTensors [w])).pipeMaps (pack s)

def baseArgs (s : Layout n) : TensorMap (Data s :: Tests s) (RowActuators.Data s :: Tests s) :=
  tensorMap [w,ε,r,z,v,q,σ,y,h] =>
    letTensor base : RowActuators.Data s := RowFamily.takePrefix w;
    yieldTensors [base,ε,r,z,v,q,σ,y,h]

def shapeArgs (s : Layout n) : TensorMap (Data s :: Tests s)
    (ShapeValues.Data s.rowShift.shift :: ShapeValues.Tests s.rowShift.shift) :=
  let keep : TensorMap (Data s :: Tests s) [Data s] := tensorMap [w,_ε,_r,_z,_v,_q,_σ,_y,_h] => yieldTensors [w]
  let tests : TensorMap (Data s :: Tests s) (ShapeValues.Tests s.rowShift.shift) :=
    tensorMap [_w,ε,_r,_z,_v,q,σ,y,h] => yieldTensors [ε,q,σ,y,h]
  (keep.pipeMaps (shapeInput s)).pairMaps tests

/-- Extend the joint row, shift and actuator candidate by a strictly positive
frequency test. The existing shift residual is shared. -/
def certificate (s : Layout n) : Certificate (Data s) (Tests s) where
  premise := ⟨[[]],tensorMap [_w,ε,_r,_z,_v,_q,_σ,_y,_h] => yieldTensors [ε]⟩
  conclusion :=
    let base := (RowActuators.certificate s).conclusion
    let shift := s.rowShift.shift
    Region.inter ⟨base.shapes,(baseArgs s).pipeMaps base.residuals⟩
      ⟨[[]],(shapeArgs s).pipeMaps ((ShapeValues.projectedArgs shift).pipeMaps (ShapeValues.frequency shift))⟩

end AlpogeBuckmaster.Translation.ShapeCandidate
