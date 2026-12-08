import Certificate.RowFamily
import Certificate.ShiftEnclosure

namespace AlpogeBuckmaster.Translation.RowShift
open NumericalCertificates RealNode ComplexNode

structure Layout (n : ℕ) where
  mesh : CellMesh.Layout n
  blocks : List (RowFamily.Block n)
  shift : ShiftEnclosure.Layout

/-- Rows and profile keys use the azimuthal order of the reported example. -/
abbrev Layout.rows (s : Layout n) : RowFamily.Layout n := ⟨s.mesh, ProfileKey.azimuthOrder, s.blocks⟩

abbrev tailWidth (s : Layout n) := (s.rows.blocks.map RowFamily.Block.width).sum
abbrev rowWidth (s : Layout n) := 4*n+1+tailWidth s
abbrev shiftWidth (s : Layout n) := (ShiftEnclosure.Data s.shift).shape.head!
abbrev joint (s : Layout n) := 4*n+tailWidth s
abbrev Data (s : Layout n) := CVec (joint s + shiftWidth s)
abbrev Tests (s : Layout n) :=
  [R0,R0,R0,CVec ((s.rows.blocks.map RowFamily.Block.tests).sum),
   Vec s.shift.chart.parameters,R0,Vec 3,Vec 3]

/-- Rotate each component so that its weight cap occupies the common slot.
Rows occupy [0, joint] and the real shift table starts at joint. -/
def rowView (s : Layout n) (w : Slot Γ (Data s)) : Step Γ (RowFamily.Data s.rows) :=
  ∑ᵀ (i) over [w[j]] => δ[j, (i + .integer (tailWidth s)) % .integer (rowWidth s)] * w

def shiftView (s : Layout n) (w : Slot Γ (Data s)) : Step Γ (ShiftEnclosure.Data s.shift) :=
  ∑ᵀ (i) over [w[j]] =>
    δ[j, .integer (joint s) + (i - .integer ScalarField.rowWeightMax.column) % .integer (shiftWidth s)] * w.re

def rowArgs (s : Layout n) : TensorMap (Data s :: Tests s) (RowFamily.Data s.rows :: RowFamily.Tests s.rows) :=
  tensorMap [w,ε,r,z,v,_q,_σ,_y,_h] =>
    letTensor rows : RowFamily.Data s.rows := rowView s w;
    yieldTensors [rows,ε,r,z,v]

def shiftArgs (s : Layout n) : TensorMap (Data s :: Tests s) (ShiftEnclosure.Data s.shift :: ShiftEnclosure.Tests s.shift) :=
  tensorMap [w,ε,_r,_z,_v,q,σ,y,h] =>
    letTensor shift : ShiftEnclosure.Data s.shift := shiftView s w;
    yieldTensors [shift,ε,q,σ,y,h]

/-- The row and shift checks share one witness and positive slack. Their
spatial coordinates, test vectors and parameter seeds range independently. -/
def certificate (s : Layout n) : Certificate (Data s) (Tests s) where
  premise := ⟨[[]],tensorMap [_w,ε,_r,_z,_v,_q,_σ,_y,_h] => yieldTensors [ε]⟩
  conclusion :=
    let rows := (RowFamily.certificate s.rows).conclusion
    let shift := (ShiftEnclosure.certificate s.shift).conclusion
    Region.inter ⟨rows.shapes, (rowArgs s).pipeMaps rows.residuals⟩
      ⟨shift.shapes, (shiftArgs s).pipeMaps shift.residuals⟩

end AlpogeBuckmaster.Translation.RowShift
