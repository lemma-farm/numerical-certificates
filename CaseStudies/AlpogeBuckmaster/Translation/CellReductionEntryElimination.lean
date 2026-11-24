import Translation.CellReductionEntryLayout
import Translation.CellReductionInstalledTree
import Translation.AssemblyEliminationNativeInstalled
import Translation.InstanceDataReductionNativeEntryConditions

namespace AlpogeBuckmaster.Translation.CellReduction.CellLayout

open NumericalCertificates Breakdown.CertCell CellCalculus
open InstanceData.Reduction (Layout rowLayout)
open InstanceData.Reduction.Native (Sources InputLayout withCharges_eq)
noncomputable section
set_option allowUnsafeReducibility true in
attribute [local reducible] InputLayout.inputs CellCalculusRecord.FiniteLayout.withCharges
  TreeCandidate.Program.read CellCalculusRecord.project
set_option hygiene false
set_option maxRecDepth 2500

variable {n width c e m : ℕ}
variable {s : Layout n width c e m} {extra : ℕ} {record : Record s extra}
    {sources : Sources s (Data s extra)} (z : CellLayout s extra record sources)
variable (l : EntryLayout s z.source z.input envelopeDegree)
variable (value : Tensor (Data s extra))
variable (passing : IncludedAt value (z.input.eliminationProgram s z.source l.query z.radial z.height).premise
  (z.input.eliminationProgram s z.source l.query z.radial z.height).conclusion)
local notation "I" => z.input.inputs s z.source value
local notation "common" => z.input.nativeRange s z.source value l.query
set_option maxHeartbeats 220000 in
set_option linter.defProp false in
/-- The elimination branch reuses the basis tests of the parent cell branch. -/
def entryEliminationChecks
    (cell : CellCalculusConditions (I).D (I).R)
    (mesh : IsCellMesh (I).D.mesh)
    (order : (I).D.azimuthOrder = (rowLayout s).rowShift.rows.azimuthOrder)
    (range : (common).Matches value)
    (energy : ∀ K : Fin (I).D.mesh.count,
      (z.input.rowEnergy s z.source value z.radial z.height K).Matches (I).R) :=
  let rawMesh : IsCellMesh (z.input.layerSource s z.source value).mesh := by
    simpa only [InputLayout.inputs, withCharges_eq, InputLayout.layerSource] using mesh
  let rawOrder : (z.input.layerSource s z.source value).azimuthOrder =
      (rowLayout s).rowShift.rows.azimuthOrder := by
    simpa only [InputLayout.inputs, withCharges_eq, InputLayout.layerSource] using order
  z.input.eliminationChecks_of_witness s z.source l.query z.radial z.height
    value passing
    (by simpa only [InputLayout.inputs] using cell) rawMesh rawOrder range
    (fun K => by simpa only [InputLayout.rowEnergy, InputLayout.inputs] using energy K)
    (z.input.entryActuatorsClosed s z.source value)

end
end AlpogeBuckmaster.Translation.CellReduction.CellLayout
