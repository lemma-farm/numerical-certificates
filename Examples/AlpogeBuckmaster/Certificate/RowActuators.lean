import Certificate.ActuatorSupport
import Certificate.RowInstance

namespace AlpogeBuckmaster.Translation.RowActuators
open NumericalCertificates RealNode ComplexNode ProfileField

structure FieldBlock where
  chart : Chart
  members : List CompactMember
  edge : Fin (ProfileField.Data chart (members.map CompactMember.rep)).shape.head!

abbrev FieldBlock.data (b : FieldBlock) := ProfileField.Data b.chart (b.members.map CompactMember.rep)
abbrev FieldBlock.width (b : FieldBlock) := b.data.shape.head!

structure Layout (n : ℕ) where
  rowShift : RowShift.Layout n
  actuator : Fin rowShift.shift.chart.parameters → FieldBlock
  actuatorWidth : ℕ
  offset : Fin rowShift.shift.chart.parameters → ℕ
  fieldFits : ∀ i, offset i + (actuator i).width ≤ actuatorWidth

abbrev rowShiftWidth (s : Layout n) := RowShift.joint s.rowShift + RowShift.shiftWidth s.rowShift
abbrev Data (s : Layout n) := CVec (rowShiftWidth s + 1 + s.actuatorWidth)
abbrev Tests (s : Layout n) := RowShift.Tests s.rowShift

/-- The original row and shift candidate occupies the complex prefix. -/
def rowTake (s : Layout n) (w : Slot Γ (Data s)) : Step Γ (RowShift.Data s.rowShift) :=
  RowFamily.takePrefix w

def rowInput (s : Layout n) : TensorMap [Data s] [RowShift.Data s.rowShift] :=
  tensorMap [w] =>
    letTensor rows : RowShift.Data s.rowShift := rowTake s w;
    yieldTensors [rows]

/-- The actuator cover reads the mesh by the same rotation and prefix as the rows. -/
def walls (s : Layout n) : TensorMap [Data s] [CellMesh.Data n] :=
  (rowInput s).pipeMaps (tensorMap [w] =>
    letTensor rows : RowFamily.Data s.rowShift.rows := RowShift.rowView s.rowShift w;
    letTensor walls : CellMesh.Data n := RowFamily.takePrefix rows;
    yieldTensors [walls])

def radius (s : Layout n) : TensorMap [Data s] [R0] :=
  tensorMap [w] =>
    letTensor h : R0 := CellRows.endpoint w (rowShiftWidth s);
    yieldTensors [h]

abbrev fieldOffset (s : Layout n) (i : Fin s.rowShift.shift.chart.parameters) := rowShiftWidth s + 1 + s.offset i

def field (s : Layout n) (i : Fin s.rowShift.shift.chart.parameters) : TensorMap [Data s] [(s.actuator i).data] :=
  tensorMap [w] =>
    letTensor v : (s.actuator i).data :=
      ∑ᵀ (j) over [w[a] as z] => δ[a, .integer (fieldOffset s i) + j] * z.re;
    yieldTensors [v]

def supportLayout (s : Layout n) : ActuatorSupport.Layout (Data s) n s.rowShift.shift.chart.parameters where
  mesh := s.rowShift.mesh
  walls := walls s
  radius := radius s
  chart i := (s.actuator i).chart
  members i := (s.actuator i).members
  edge i := (s.actuator i).edge
  field := field s

def rowArgs (s : Layout n) : TensorMap (Data s :: Tests s) (RowShift.Data s.rowShift :: Tests s) :=
  tensorMap [w,ε,r,z,v,q,σ,y,h] =>
    letTensor rows : RowShift.Data s.rowShift := rowTake s w;
    yieldTensors [rows,ε,r,z,v,q,σ,y,h]

def supportArgs (s : Layout n) : TensorMap (Data s :: Tests s) (Data s :: ActuatorSupport.Tests) :=
  tensorMap [w,ε,r,z,_v,_q,_σ,_y,_h] => yieldTensors [w,ε,r,z]

/-- One candidate verifies the row and shift checks, the scalar row bound,
compact actuator support bounds, and the cover of the shared mesh. -/
def certificate (s : Layout n) : Certificate (Data s) (Tests s) where
  premise := ⟨[[]],tensorMap [_w,ε,_r,_z,_v,_q,_σ,_y,_h] => yieldTensors [ε]⟩
  conclusion :=
    let rows := (RowInstance.certificate s.rowShift).conclusion
    let support := (ActuatorSupport.certificate (supportLayout s)).conclusion
    Region.inter ⟨rows.shapes,(rowArgs s).pipeMaps rows.residuals⟩
      ⟨support.shapes,(supportArgs s).pipeMaps support.residuals⟩

end AlpogeBuckmaster.Translation.RowActuators
