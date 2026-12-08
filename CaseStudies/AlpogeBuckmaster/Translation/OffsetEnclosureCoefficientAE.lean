import Translation.OffsetEnclosureDefectPrograms
import Translation.OffsetEnclosureSpatialSound
import Translation.OffsetEnclosurePaperBounds

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates RealNode Breakdown
open Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open InstantiationCandidate (Layout)
open MeasureTheory
noncomputable section

/-- The derivative slots read the Cartesian derivative entries of the
same field whose value and time derivative appear in the defect program. -/
private theorem jacobian_of_spatial {s : Layout n} {b : Tensor (ReductionCandidate.Data s)}
    {q : Fin (count s) → ℝ} {t : ℝ} {y : Space} {J : SpatialJet s}
    {F : ℝ → Space → Space} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (h : J.eval (fieldInput s b q t y) = spatialResult F H t y) : JacobianAt s q t y b J F :=
  congrArg (fun v : Tuple Tensor [DefectFields.J3,DefectFields.H3] => v.get .here) h

private theorem hessian_of_spatial {s : Layout n} {b : Tensor (ReductionCandidate.Data s)}
    {q : Fin (count s) → ℝ} {t : ℝ} {y : Space} {J : SpatialJet s}
    {F : ℝ → Space → Space} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (h : J.eval (fieldInput s b q t y) = spatialResult F H t y) : HessianAt s q t y b J H :=
  congrArg (fun v : Tuple Tensor [DefectFields.J3,DefectFields.H3] => v.get (.next .here)) h

set_option maxHeartbeats 1200000 in
/-- Each finite coefficient field used by the ball residual agrees with
the corresponding fixed-phase paper coefficient almost everywhere. -/
theorem coefficientProgram_ae (s : Layout n) (m : ℕ) (w : (candidate s m).witness)
    (D : CellLayerData (count s) C nE nM) (O : OffsetExpansionEntry (count s))
    (agree : Agrees) (symmetries : ProfileSymmetries)
    (act : D.cert.actuator = actuatorModel s (baseData s m w.val)) (a : Coefficient (count s)) (t : ℝ) :
    let b := baseData s m w.val
    let R := profile s b
    let Pr := InstantiationCandidate.decodePressure s (ReductionCandidate.core s b)
    ∀ᵐ y : Space ∂volume,
      coefficientAt s b (coefficientProgram s a) t y = paperCoefficient D R Pr (linkedOffset s b O) a t y := by
  intro b R Pr
  cases a with
  | centre =>
    filter_upwards [centreSpatial_ae s m w symmetries 0, ae_pressureCoefficientJet_eq s m w 0 0 t] with y hc hp
    exact centreCoefficient_eq s m w O D agree act (centreSpatial s) 0 t y (hc t).1
      (jacobian_of_spatial (hc t).2) (hessian_of_spatial (hc t).2) hp
  | linear i =>
    filter_upwards [centreSpatial_ae s m w symmetries 0, tangentSpatial_ae s m w symmetries i 0,
      ae_pressureCoefficientJet_eq s m w i.succ 0 t] with y hc hi hp
    exact linearCoefficient_eq s m w O D agree act i (centreSpatial s) (tangentSpatial s i) 0 t y
      (hc t).1 (hi t).1 (jacobian_of_spatial (hc t).2) (jacobian_of_spatial (hi t).2)
      (hessian_of_spatial (hi t).2) hp
  | quadratic i l =>
    filter_upwards [tangentSpatial_ae s m w symmetries i 0, tangentSpatial_ae s m w symmetries l 0] with y hi hl
    exact quadraticCoefficient_eq s m w O agree i l (tangentSpatial s i) (tangentSpatial s l) 0 t y
      (hi t).1 (hl t).1 (jacobian_of_spatial (hi t).2) (jacobian_of_spatial (hl t).2)

end
end AlpogeBuckmaster.Translation.OffsetEnclosure
