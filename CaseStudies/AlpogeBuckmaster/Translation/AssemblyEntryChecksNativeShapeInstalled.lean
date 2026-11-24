import Translation.InstanceDataReductionNativeInputs

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates Breakdown.CertCell
noncomputable section
set_option hygiene false

variable (s : Reduction.Layout n width c e m) (a : Sources s P)
    (v : InputLayout s a) (w : Tensor P)
local notation "B" => entries s a v.shells v.offset w
local notation "D" => replayData s a w v.reps B
local notation "same" => cellMesh s a w v.reps B

set_option maxRecDepth 2400 in
set_option maxHeartbeats 750000 in
theorem InputLayout.testCount_at (K : Fin (D).mesh.count) (ι : ℤ × ℤ) :
    (D).rows.testCount K ι =
      (((RowFamily.findBlock (rowLayout s).rowShift.rows
        (K.cast (congrArg CellMesh.count (same)).symm) ι).map fun i =>
        (RowFamily.block (rowLayout s).rowShift.rows i).tests).getD 0) := rfl

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
