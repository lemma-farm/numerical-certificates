import Translation.ReductionScalars

namespace AlpogeBuckmaster.Translation.ReductionScalars

open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.CellReduction.Instantiation
open ReductionAdjoint (Layout parameters)
open private withQuad from Translation.ReductionAdjoint
noncomputable section

def reductionAmbient (s : Layout n) (w : Tensor (ReductionScalars.Data s))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n) :
    CellLayerData (parameters s) C nE nM :=
  let v := baseData s w
  let a := ReductionAdjoint.baseData s v
  let p := FrozenEnclosureCandidate.potentialData s.base a
  let S := CertificateScalars.ambientData (shape s) (shapeData s w) D
  let T := ReductionAdjoint.ambientData s v S
  let U := FrozenEnclosureCandidate.withModel s.base.base (FrozenEnclosureCandidate.shiftTable s.base a) T
  LinkedPotentials.pinAmbient s.base p U count

def reductionEntries (s : Layout n) (w : Tensor (ReductionScalars.Data s))
    (B : ReductionEntries (parameters s)) : ReductionEntries (parameters s) :=
  let v := baseData s w
  let a := ReductionAdjoint.baseData s v
  FrozenEnclosureCandidate.withModelNumbers s.base a (withQuad s v B)

theorem reductionAmbient_count (s : Layout n) (w : Tensor (ReductionScalars.Data s))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n) :
    (reductionAmbient s w D count).mesh.count = n := count

/-- Expose the linked reduction and the installed ambient data without unfolding
the dependent record in downstream projection proofs. -/
theorem coreData_eq (s : Layout n) (w : Tensor (ReductionScalars.Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n) (B : ReductionEntries (parameters s)) :
    coreData s w reps D count B =
      ReductionCandidate.decodedData s.base.base (ReductionAdjoint.reductionData s (baseData s w)) reps
        (reductionAmbient s w D count) (reductionAmbient_count s w D count) (reductionEntries s w B) := rfl

end
end AlpogeBuckmaster.Translation.ReductionScalars
