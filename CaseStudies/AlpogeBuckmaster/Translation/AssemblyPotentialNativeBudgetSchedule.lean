import Translation.AssemblyPotentialNativeCornerStatic
import Translation.AssemblyPotentialNativeCoverProgram
import Translation.AssemblyPotentialNativeWaveSchedule
import Translation.CellReductionCoverCertificate

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode Breakdown Breakdown.CertCell Assembly CellCalculus
open CellReduction (SharedRows)
open CellCalculusRecord
open AssemblyPotential AssemblyPotential.Packed
noncomputable section
set_option hygiene false

variable {n width c e m : ℕ}
variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
local notation "l" => a.cells.forReduction s a.reduction
local notation "model" => rowModelInput s a
local notation "O" => staticLocalOperands l v.assembly s.model model

variable (credit : Fin (l).patchCount → ℤ × ℤ)

def InputLayout.potentialBudgetRows : SharedRows P :=
  [⟨_,(O).certificate⟩,⟨_,cornerBudgetCertificate l v.assembly s.model model credit⟩,
    ⟨_,potentialCoverCertificate s a v credit⟩,⟨_,v.waveCertificate s a⟩]

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
