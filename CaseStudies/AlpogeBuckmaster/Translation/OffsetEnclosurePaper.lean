import Translation.OffsetEnclosurePaperBounds
import Translation.OffsetEnclosureProgramAE

namespace AlpogeBuckmaster.Translation.ReductionOffset
open NumericalCertificates RealNode Breakdown
open Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open MeasureTheory OffsetEnclosure
noncomputable section

set_option maxHeartbeats 1800000 in
/-- The finite pairing and tail programs imply the paper offset condition.
The supplied paper fields are the projections of the common reduction data. -/
theorem offsetExpansion_of_checkedPrograms (s : ReductionAdjoint.Layout n) (m : ℕ) (w : (checkedPrograms s m).witness)
    (D : CellLayerData (count s) C nE nM) (O₀ : OffsetExpansionEntry (count s))
    (agree : Agrees) (symmetries : ProfileSymmetries) :
    let c := s.base.base
    let packed := extensionData c m (reductionView s) w.val
    let b := OffsetEnclosure.baseData c m packed
    let R := profile c b
    let Pr := InstantiationCandidate.decodePressure c (ReductionCandidate.core c b)
    let Z := adjoints c b
    let O := linkedOffset c b (withPackedOffset c m packed O₀)
    (∀ j ∈ D.cert.adjointSet, (shiftLayout c).adjoint j = true) →
    (∀ i j, D.cert.frame i j = sampledFrame c b (pairCoord i j)) →
    D.cert.params = defectDomain c b →
    D.cert.actuator = actuatorModel c b →
    D.cert.profile = R.field → D.cert.profileSecondDeriv = R.secondDeriv →
    (∀ q t y, D.cert.pressureGrad q t y = gradient
      (fun z => Pr.pressure R q t z - ‖D.cert.profile q t z‖ ^ 2 / 2) y) →
    IsOffsetExpansionEntry {D with cert := Offset.withOffsetData D.cert O} R Pr Z O := by
  intro c packed b R Pr Z O active frame dom act vel hess pressure
  let fields := coefficientProgram c
  let defect := defectProgram c
  let pairs := pairWitness s m fields defect w
  let base := withoutPairs c m fields pairs
  have selection : base.val = packed := pairWitness_data s m fields defect w
  have identity : OffsetEnclosure.baseData c m base.val = b := congrArg (OffsetEnclosure.baseData c m) selection
  apply offsetExpansion_of_program_agreement s m w D O₀ agree active frame dom
  · intro a t
    have ae := coefficientProgram_ae c m base D (withPackedOffset c m packed O₀) agree symmetries
      (by rwa [identity]) a t
    dsimp only at ae
    rwa [identity] at ae
  · intro q t
    have ae := defectProgram_ae c m base D.cert (withPackedOffset c m packed O₀) agree symmetries
      (by rwa [identity]) (by rwa [identity]) (by rwa [identity]) q t
    dsimp only at ae
    rw [identity] at ae
    exact ae (pressure q t)

end
end AlpogeBuckmaster.Translation.ReductionOffset
