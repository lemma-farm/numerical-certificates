import Translation.AssemblyCellCouplingStatic
import Translation.ModeCoverNative
import Translation.ExteriorChargeValues
import Certificate.ModeCoverWeightLabels
import Auxiliary.FarFieldValues

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates ComplexNode Breakdown.CertCell CellCalculus CellCalculusRecord
open Breakdown.CellCert.GivenFields (ChartParams)
open Assembly
noncomputable section

/-- One table supplies the local off-mode cover and both exterior pieces.
The exterior charges and far-field entry share the same exterior projection. -/
structure CoverViews (P : TensorTy) (n e m exteriorWidth : ℕ) where
  labels : ModeCoverLabels.Layout e m
  width : ℕ
  tables : CoefficientEnclosure.CoverTableLayout width n labels
  data : TensorMap [P] [CVec width]
  cellShift : Fin n → labels.Bucket → WeightEnclosure.ChartBoundLayout width
  charges : ExteriorCoverData.ChargeLayout exteriorWidth

variable {shift : RowShift.Layout n} (l : FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k (Fin c) e m) (same : l.toLayout.mesh w = D.mesh)
    {p : CellPlan n} (v : p.Inputs P l.rowCount k) (g : CoverViews P n e m ext)
    (weights : WeightEnclosure.Layout weightWidth c e m) (chart : ChartParams)
    (far : FarField.Layout ext n c e m) (farData : TensorMap [P] [CVec ext])
local notation "Q" => l.withCharges w D same
local notation "R" => l.decodeWithPins w D same

/-- The only row input here belongs to the same dependent signed tree.
All assembly, coupling, and cover fields are read from fixed finite views. -/
def CoverViews.rawEntries {T : TreeEntry Q R} (rows : RowEntry Q R T) : CellLayerEntries Q R T :=
  let cls := WeightEnclosure.LabelAlignment.classes weights g.labels
  let table := project g.data w
  let exterior := project farData w
  { assembly := decodeAssembly (p.axes l w D same) (v.blockTables l w D same) (AssemblyRows.cellActuatorModel Q)
    coupling := AssemblyCouplingPacked.decode (v.couplingLayout l w D same) w
    offModes := ModeCoverNative.decodeOff Q g.labels cls g.tables g.cellShift l chart table
      (congrArg CellMesh.count same).symm w
    exterior := ModeCoverNative.decodeExterior Q g.labels cls g.tables chart table
      (ExteriorCoverData.decodeCharges far g.charges exterior)
    farField := FarField.decode far exterior
    rows := rows }

/-- The checked actuator closure equips these same entries with their proof adapter. -/
def CoverViews.seeds {T : TreeEntry Q R} (rows : RowEntry Q R T)
    (closed : ∀ i, (D.actuatorValues i).IsConjugateClosed D.mesh.box) :
    PackedSeeds P (p.axes l w D same) T :=
  let Y := g.rawEntries l w D same v weights chart far farData rows
  { actuatorClosed := closed, coupling := v.couplingLayout l w D same, offModes := Y.offModes,
    exterior := Y.exterior, farField := Y.farField, rows := rows }

def CoverViews.entries {T : TreeEntry Q R} (rows : RowEntry Q R T)
    (closed : ∀ i, (D.actuatorValues i).IsConjugateClosed D.mesh.box) : CellLayerEntries Q R T :=
  decodePackedEntries (p.axes l w D same) (v.blockTables l w D same)
    (g.seeds l w D same v weights chart far farData rows closed) w

theorem CoverViews.entries_farField {T : TreeEntry Q R} (rows : RowEntry Q R T)
    (closed : ∀ i, (D.actuatorValues i).IsConjugateClosed D.mesh.box) :
    (g.entries l w D same v weights chart far farData rows closed).farField =
      FarField.decode far (project farData w) := rfl

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
