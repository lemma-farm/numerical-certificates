import Translation.InstanceDataReductionNativeRows

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates Breakdown.CertCell CellCalculus
noncomputable section
set_option hygiene false
set_option maxRecDepth 2400
set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.FiniteLayout.withCharges

variable (s : Reduction.Layout n width c e m) (a : Sources s P)
  (v : InputLayout s a) (w : Tensor P)

local notation "I" => InputLayout.inputs s a v w
local notation "p" => v.treeLayout s a w
local notation "d" => v.treeTables s a w
local notation "r" => v.rowsLayout s a w
local notation "Q" => CellCalculusRecord.FiniteLayout.withCharges (cellLayout s a) w
  (v.layerSource s a w) (v.sameMesh s a w)
local notation "R₀" => CellCalculusRecord.FiniteLayout.decodeWithPins (cellLayout s a) w
  (v.layerSource s a w) (v.sameMesh s a w)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2000 in
/-- Replay the checked row reasons and the global, kernel and gauge checks
on the rows installed by the native input decoder. -/
theorem InputLayout.rowConditions_of_checks
    (pass : TreeRowConditions.Checks (D := Q) (R := R₀) p d r (I).N.globalError)
    (cell : CellCalculusConditions Q R₀)
    (reasons : TreeRowConditions.DecodedReasons (D := Q) (R := R₀) p d r)
    (gauge : TreeRowConditions.DecodedGaugeChecks (D := Q) (R := R₀) p d r) :
    RowConditionsGiven I := by
  have checked : Assembly.TreeRowConditions Q R₀ (I).N.globalError
      (TreeCandidate.decode p d) (TreeRowConditions.decodeRows (D := Q) (R := R₀) p d r) :=
    TreeRowConditions.of_checks (D := Q) (R := R₀) (e := (I).N.globalError) p d r pass cell.layouts_valid reasons
  have installedGauge : (I).T.GaugeKeyConditions ∧ (I).T.RealKeyConditions ∧
      (I).T.GaugeRowTransport (I).Y.rows.rowVec := by
    simpa only [TreeRowConditions.DecodedGaugeChecks, InputLayout.inputs,
      AssemblyCellBlocks.Packed.CoverViews.rawEntries,
      InputLayout.treeLayout, InputLayout.treeTables, InputLayout.treeCodes, InputLayout.rowsLayout,
      InputLayout.layerSource, InputLayout.sameMesh, InputLayout.keyValues, cellLayout] using! gauge
  refine ⟨?_, installedGauge.1, installedGauge.2.1, installedGauge.2.2⟩
  simpa only [InputLayout.inputs, AssemblyCellBlocks.Packed.CoverViews.rawEntries,
    InputLayout.treeLayout, InputLayout.treeTables, InputLayout.treeCodes, InputLayout.rowsLayout,
    InputLayout.layerSource, InputLayout.sameMesh, InputLayout.keyValues, cellLayout] using checked

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
