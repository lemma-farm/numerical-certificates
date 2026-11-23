import PaperDefinitions

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open MeasureTheory Breakdown Breakdown.AdjointDefect

noncomputable section

set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

/-- Joint continuity suffices for measurability of the actual time derivative,
including its totalized values at points without a derivative. -/
theorem timeDerivative_measurable {F : ℝ → Space → Space}
    (h : Continuous (Function.uncurry F)) :
    Measurable (Function.uncurry (timeDerivative F)) := by
  have g : Continuous (Function.uncurry (fun (y : Space) (σ : ℝ) => F σ y)) :=
    h.comp continuous_swap
  exact (measurable_deriv_with_param g).comp measurable_swap

theorem transposeApply_measurable {α : Type*} [MeasurableSpace α]
    {K : α → Space →L[ℝ] Space} {F : α → Space} (hK : Measurable K) (hF : Measurable F) :
    Measurable (fun z => transposeApply (K z) (F z)) := by
  unfold transposeApply
  refine Finset.measurable_sum _ fun i _ => ?_
  have hi : Measurable (fun z => inner ℝ ((K z) (unitVector i)) (F z)) :=
    ((ContinuousLinearMap.measurable_apply (unitVector i)).comp hK).inner hF
  exact hi.smul measurable_const

theorem freeTerm_measurable {W F : ℝ → Space → Space}
    (hW : Continuous (Function.uncurry W)) (hF : Measurable (Function.uncurry F)) :
    Measurable (fun z : ℝ × Space => transposeApply (fderiv ℝ (W z.1) z.2) (F z.1 z.2)) :=
  transposeApply_measurable (measurable_fderiv_with_param ℝ hW) hF

private theorem linearApply_measurable {α : Type*} [MeasurableSpace α]
    {K : α → Space →L[ℝ] Space} {F : α → Space} (hK : Measurable K) (hF : Measurable F) :
    Measurable (fun z => K z (F z)) := by
  have hf : Continuous (fun p : (Space →L[ℝ] Space) × Space => p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  exact hf.measurable.comp (hK.prodMk hF)

theorem centreResidual_measurable {W F : ℝ → Space → Space} (P : ℝ)
    (hW : Continuous (Function.uncurry W)) (hF : Continuous (Function.uncurry F)) :
    Measurable (Function.uncurry (adjointTransport P W F)) := by
  have D := measurable_fderiv_with_param ℝ hF
  have hshift := (freeTerm_measurable hW hF.measurable).sub (linearApply_measurable D hW.measurable)
  have hx : Measurable (fun p : ℝ × Space => fderiv ℝ (F p.1) p.2 p.2) :=
    linearApply_measurable D measurable_snd
  exact ((((timeDerivative_measurable hF).const_smul (-(1/P))).sub hF.measurable).sub
    (hx.const_smul (1/2 : ℝ))).add hshift

theorem matrixDivergence_measurable {K : ℝ → Space → Space →L[ℝ] Space}
    (h : Continuous (Function.uncurry K)) :
    Measurable (fun z : ℝ × Space => matrixDivergence (K z.1) z.2) := by
  unfold matrixDivergence
  exact Finset.measurable_sum _ fun i _ => (ContinuousLinearMap.measurable_apply (unitVector i)).comp
    (measurable_fderiv_apply_const_with_param ℝ h (unitVector i))

theorem secondDerivTrace_measurable {F : ℝ → Space → Space}
    (h : Continuous (fun z : ℝ × Space => fderiv ℝ (F z.1) z.2)) :
    Measurable (fun z : ℝ × Space => secondDerivTrace (secondDeriv (F z.1) z.2)) := by
  unfold secondDerivTrace secondDeriv
  exact Finset.measurable_sum _ fun i _ => (ContinuousLinearMap.measurable_apply (unitVector i)).comp
    (measurable_fderiv_apply_const_with_param ℝ (f := fun σ y => fderiv ℝ (F σ) y) h (unitVector i))

theorem gradientAt_measurable {p : ℝ → Space → ℝ}
    (h : Continuous (Function.uncurry p)) :
    Measurable (fun z : ℝ × Space => gradientAt (p z.1) z.2) := by
  unfold gradientAt
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_fderiv_apply_const_with_param ℝ h (unitVector i)).smul measurable_const

theorem remainderField_measurable (w : ℝ) {T : ℝ → Space → Space}
    {K : ℝ → Space → Space →L[ℝ] Space} (p : PotentialData)
    (hT : Measurable (Function.uncurry T))
    (hK : Continuous (Function.uncurry K))
    (hp : Continuous (Function.uncurry p.pressure))
    (ht : Continuous (fun z : ℝ × Space => fderiv ℝ (p.theta z.1) z.2))
    (hf : Continuous (fun z : ℝ × Space => fderiv ℝ (p.phi z.1) z.2))
    (hq : Continuous (Function.uncurry p.flux)) :
    Measurable (Function.uncurry (remainderField w T K p)) :=
  (((((hT.sub (matrixDivergence_measurable hK)).add (gradientAt_measurable hp)).add
    (secondDerivTrace_measurable ht)).add ((secondDerivTrace_measurable hf).const_smul w)).sub
      (matrixDivergence_measurable hq))

theorem pinFlux_continuous (r : AdjointDefectEntry k)
    (field : Continuous (fun z : ℝ × Space => fderiv ℝ (r.field z.1) z.2))
    (generator : ∀ l, Continuous (fun z : ℝ × Space => fderiv ℝ (r.pins.generator l z.1) z.2)) :
    Continuous (Function.uncurry r.pinFlux) := by
  have adjoint : Continuous (fun A : Space →L[ℝ] Space => ContinuousLinearMap.adjoint A) :=
    ContinuousLinearMap.adjoint.continuous
  unfold Function.uncurry AdjointDefectEntry.pinFlux
  exact field.sub (continuous_finsetSum _ fun l _ =>
    ((generator l).sub (adjoint.comp (generator l))).const_smul (r.pinCoef l))

/-- Sufficient joint continuity of the decoded fields and their first
spatial jets gives the centre row's measurable residual. -/
theorem centreRemainder_measurable (d : ExtendedCertificateData k) (r : AdjointDefectEntry k)
    (q : Fin k → ℝ)
    (centre : Continuous (Function.uncurry (r.centre q)))
    (field : Continuous (Function.uncurry r.field))
    (fieldGrad : Continuous (fun z : ℝ × Space => fderiv ℝ (r.field z.1) z.2))
    (generatorGrad : ∀ l, Continuous (fun z : ℝ × Space => fderiv ℝ (r.pins.generator l z.1) z.2))
    (pressure : Continuous (Function.uncurry r.centrePotential.pressure))
    (thetaGrad : Continuous (fun z : ℝ × Space => fderiv ℝ (r.centrePotential.theta z.1) z.2))
    (phiGrad : Continuous (fun z : ℝ × Space => fderiv ℝ (r.centrePotential.phi z.1) z.2))
    (flux : Continuous (Function.uncurry r.centrePotential.flux)) :
    AEStronglyMeasurable (Function.uncurry
      (remainderField d.weight (r.centreResidual q) r.pinFlux r.centrePotential)) volume :=
  (remainderField_measurable d.weight r.centrePotential
    (centreResidual_measurable r.centrePeriod centre field) (pinFlux_continuous r fieldGrad generatorGrad)
    pressure thetaGrad phiGrad flux).aestronglyMeasurable

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
