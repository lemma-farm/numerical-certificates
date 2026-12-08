import Translation.CellReductionEntryInstalled
import Translation.CellReductionEntryPivotBasis
import Translation.AssemblyEntryChecksNativeRemainderSource
import Translation.InstanceDataReductionNativeCompanionsChargeProgram
import Translation.InstanceDataReductionNativeRowsReplay

namespace AlpogeBuckmaster.Translation.CellReduction.CellLayout
open NumericalCertificates Breakdown.CertCell CellCalculus
open InstanceData.Reduction (Layout)
open InstanceData.Reduction.Native
open AssemblyEntryChecksNative (nativeRowShiftWitness nativeRowWitness_matches)
noncomputable section
set_option hygiene false
set_option maxRecDepth 2400
set_option maxHeartbeats 1400000

variable {s : Layout n width c e m} {extra : ℕ} {record : Record s extra}
    {sources : Sources s (Data s extra)} (z : CellLayout s extra record sources)
variable (l : EntryLayout s z.source z.input envelopeDegree)
    (companions : SharedRows (Data s extra))
local notation "a" => z.source
local notation "v" => z.input
local notation "p" => z.entryPrograms l companions

variable (w : (p).certificate.witness)
local notation "I" => (v).inputs s a w.val

/-- Replay all row and gauge clauses using the fixed reason suffix and the
row geometry and pivot bases already checked by the installed parent. -/
theorem entryTreeRows_of_pass (parent : z.certificate.witness) (same : parent.val = w.val)
    (inst : Instance.IsRowInstance (I).D (I).X.rowWeightMax)
    (cell : CellCalculusConditions (I).D (I).R) :
    RowConditionsGiven I := by
  let pass := (p).rowsPass w
  let base := l.baseRowPass z.radial z.height z.pivotBasis pass
  let reasonPass := l.reasonPass z.radial z.height z.pivotBasis pass
  have sameReason : reasonPass.val = w.val := rfl
  let reasons : (l.reasonCheck z.pivotBasis).witness :=
    ⟨w.val, sameReason ▸ reasonPass.property⟩
  have sameBase : base.val = w.val := rfl
  let reductionPass := reductionPass_of_chargeWitness s a (z.entryChargePass l companions w)
  let row := nativeRowShiftWitness s ⟨(a).data w.val,reductionPass⟩
  let basisProgram := (cellLayout s a).toLayout.pivotBasisCertificate z.pivotBasis
  have basis : IncludedAt w.val basisProgram.premise basisProgram.conclusion :=
    (congrArg (fun x => IncludedAt x basisProgram.premise basisProgram.conclusion) same).mp
      (z.entryPivotBasisPass parent)
  have rowData := nativeRowWitness_matches s a w.val reductionPass
  refine (v).rowConditions_of_witness s a l.gauge z.pivotBasis l.reasonData reasons base sameBase row
    rowData ?_ ?_ ?_ ?_ basis
  · simpa only [InputLayout.inputs, reasons] using! cell
  · simpa only [InputLayout.inputs, CellCalculusRecord.FiniteLayout.withCharges, reasons]
      using! inst.values.mesh_valid
  · rfl
  · exact inst.values.azimuth_pos.ne'

end
end AlpogeBuckmaster.Translation.CellReduction.CellLayout
