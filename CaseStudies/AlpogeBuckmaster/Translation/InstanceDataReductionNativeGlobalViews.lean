import Translation.InstanceDataReductionNativeInputs
import Translation.TreeRowNativeGlobal
import Translation.WeightEnclosureReductionPrograms

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates RealNode Breakdown.CertCell
open TreeCandidate.Program
open TreeCandidate.Packed (GlobalScalars)
noncomputable section

variable (s : Reduction.Layout n width c e m) (a : Sources s P)
  (v : InputLayout s a) (w : Tensor P)

private def shiftColumn (f : ScalarField) : Values P R0 :=
  ((a.reduction.pipeMaps (WeightEnclosure.Cumulative.packedShift s)).pipeMaps
    (tensorMap [u] =>
      letTensor value : R0 := ShiftEnclosure.readAt u f.column;
      yieldTensors [value]))

def InputLayout.globalScalars : GlobalScalars P :=
  ⟨shiftColumn s a .coercivity,shiftColumn s a .multiplierWeight,shiftColumn s a .pinWeight,v.globalError⟩

set_option maxHeartbeats 750000 in
private theorem shiftColumn_at (f : ScalarField) :
    TreeCandidate.Packed.scalarValue (shiftColumn s a f) w =
      ShiftEnclosure.packedEntry (shift s (a.data w)) 0 f.column := by
  let o : Coord [] := fun i => Fin.elim0 i
  let u := a.data w
  unfold TreeCandidate.Packed.scalarValue
  rw [shiftColumn, read_pipeMaps, read_pipeMaps]
  change (ShiftEnclosure.readAt (.here : Slot [_] _) f.column).eval
    (.cons (read (WeightEnclosure.Cumulative.packedShift s) u) .nil) o = _
  unfold TreeCandidate.Program.read
  rw [WeightEnclosure.Cumulative.packedShift_eval]
  exact ShiftEnclosure.readAt_eval .here f.column _ o

theorem InputLayout.globalError_at :
    TreeCandidate.Packed.scalarValue (v.globalScalars s a).error w = (v.inputs s a w).N.globalError :=
  rfl

theorem InputLayout.coercivity_at :
    TreeCandidate.Packed.scalarValue (v.globalScalars s a).coercivity w = (v.inputs s a w).D.coercivity := by
  exact shiftColumn_at s a w .coercivity

theorem InputLayout.weight_at :
    TreeCandidate.Packed.scalarValue (v.globalScalars s a).multiplierWeight w =
      (v.inputs s a w).D.cert.multiplierWeight := by
  exact shiftColumn_at s a w .multiplierWeight

theorem InputLayout.pinWeight_at :
    TreeCandidate.Packed.scalarValue (v.globalScalars s a).pinWeight w = (v.inputs s a w).D.pinWeight := by
  exact shiftColumn_at s a w .pinWeight

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
