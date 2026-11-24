import Translation.AssemblyPotentialNativeCoverLabels
import Translation.AssemblyPotentialNativeCoverMask
import Translation.InstanceDataReductionNativeInputs
import Translation.InstanceDataModes

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates Breakdown.CertCell AssemblyPotential.Packed
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2600

/-- Reference harmonics depend only on the declared representative modes. -/
def staticPotentialReferenceLabels (s : Reduction.Layout n width c e m) : Finset (ℤ × ℤ) :=
  (InstanceData.fieldModes ((rowLayout s).rowShift.shift.refMembers)).image
    (labelHarmonic ProfileKey.azimuthOrder)

variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
local notation "L" => a.cells.forReduction s a.reduction
private def potentialCoverRegions (credit : Fin (L).patchCount → ℤ × ℤ) : List (Region P (AssemblyGamma.NativeCertificate.Tests 0)) :=
  AssemblyPotential.Packed.coverLabelRegion L v.assembly s.model (staticPotentialReferenceLabels s) ProfileKey.azimuthOrder credit ::
    (List.finRange n).map (coverProjectionRegion L v.assembly)

/-- The static mode incidence checks and the masked projection read the same assembly. -/
def potentialCoverCertificate (credit : Fin (L).patchCount → ℤ × ℤ) : Certificate P (AssemblyGamma.NativeCertificate.Tests 0) :=
  AssemblyGamma.NativeCertificate.certificate (potentialCoverRegions s a v credit)

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
