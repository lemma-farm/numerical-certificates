import Translation.OffsetEnclosureMovingDefect
import Translation.OffsetEnclosureMovingSpatial
import Translation.OffsetEnclosureCoefficientAE
import Translation.OffsetEnclosureDefect

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates RealNode Breakdown
open Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open InstantiationCandidate (Layout)
open MeasureTheory
open private jacobian_of_spatial hessian_of_spatial from Translation.OffsetEnclosureCoefficientAE
noncomputable section

set_option maxHeartbeats 900000 in
/-- The concrete moving evaluator agrees almost everywhere with the paper's
defect once the common data fields are read from the same decoder. -/
theorem defectProgram_ae (s : Layout n) (m : ℕ) (w : (candidate s m).witness)
    (D : ExtendedCertificateData (count s)) (O : OffsetExpansionEntry (count s))
    (agree : Agrees) (symmetries : ProfileSymmetries)
    (act : D.actuator = actuatorModel s (baseData s m w.val))
    (vel : D.profile = (profile s (baseData s m w.val)).field)
    (hess : D.profileSecondDeriv = (profile s (baseData s m w.val)).secondDeriv)
    (q : Fin (count s) → ℝ) (t : ℝ) :
    let b := baseData s m w.val
    let R := profile s b
    let Pr := InstantiationCandidate.decodePressure s (ReductionCandidate.core s b)
    (∀ y, D.pressureGrad q t y =
        gradient (fun z => Pr.pressure R q t z - ‖D.profile q t z‖ ^ 2 / 2) y) →
    ∀ᵐ y : Space ∂volume,
      defectAt s b (defectProgram s) q t y = (Offset.withOffsetData D (linkedOffset s b O)).defect q t y := by
  intro b R Pr grad
  filter_upwards [movingSpatial_ae s m w symmetries q,
    ae_pressureJet_eq s m w q t, ae_pressure_differentiableAt s m w q t] with y hW hp dp
  have d : DifferentiableAt ℝ (D.profile q t) y := by rw [vel]; exact (hW t).1
  have J : JacobianAt s q t y b (movingSpatial s) (D.profile q) := by
    rw [vel]
    exact jacobian_of_spatial (hW t).2
  have H : HessianAt s q t y b (movingSpatial s) (D.profileSecondDeriv q) := by
    rw [hess]
    exact hessian_of_spatial (hW t).2
  exact movingDefect_eq s m w O D agree act vel (movingSpatial s) q t y d J H dp (grad y) hp

end
end AlpogeBuckmaster.Translation.OffsetEnclosure
