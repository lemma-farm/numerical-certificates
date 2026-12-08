import Translation.MovedRadialSmooth
import Translation.ProfileChart

namespace AlpogeBuckmaster.Translation.ProfileKey
open NumericalCertificates RealNode Breakdown Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation
open Set Filter
open scoped Topology
noncomputable section

private def radius (L t : ℝ) := L*t/(1-t)
private def radiusT (L t : ℝ) := L/(1-t)^2
private def radiusTT (L t : ℝ) := 2*L/(1-t)^3
private def sqT (L t : ℝ) := 2*radius L t*radiusT L t
private def sqTT (L t : ℝ) := 2*(radiusT L t)^2+2*radius L t*radiusTT L t

def slopeFormula (j : ℤ) (L A B rate : ℝ) (S : StepProfile) (t : ℝ) : ℝ :=
  (j : ℝ) * (2*A*(radius L t)^2/(B+(radius L t)^2) + rate*StepPhase.chartJet S 0 t)

def slopeFormulaT (j : ℤ) (L A B rate : ℝ) (S : StepProfile) (t : ℝ) : ℝ :=
  (j : ℝ) * (2*A*B*sqT L t/(B+(radius L t)^2)^2 + rate*StepPhase.chartJet S 1 t)

def slopeFormulaTT (j : ℤ) (L A B rate : ℝ) (S : StepProfile) (t : ℝ) : ℝ :=
  let D := B+(radius L t)^2
  (j : ℝ) * (2*A*B*(sqTT L t/D^2 - 2*(sqT L t)^2/D^3) + rate*StepPhase.chartJet S 2 t)

private theorem radius_hasDerivAt (L t : ℝ) (h : 1-t ≠ 0) :
    HasDerivAt (radius L) (radiusT L t) t := by
  have d := ((hasDerivAt_id t).const_mul L).div ((hasDerivAt_id t).const_sub 1) h
  convert d using 1
  · rfl
  · simp only [radiusT,id_eq]
    ring

private theorem radiusT_hasDerivAt (L t : ℝ) (h : 1-t ≠ 0) :
    HasDerivAt (radiusT L) (radiusTT L t) t := by
  have d := (hasDerivAt_const t L).div (((hasDerivAt_id t).const_sub 1).fun_pow 2) (pow_ne_zero 2 h)
  convert d using 1
  · rfl
  · simp only [radiusTT,id_eq]
    field_simp <;> ring

theorem slopeFormula_hasDerivAt (j : ℤ) (L A B rate : ℝ) (S : StepProfile) {edge t : ℝ}
    (valid : IsStepProfile S edge) (hB : 0 < B) (ht : t < 1) :
    HasDerivAt (slopeFormula j L A B rate S) (slopeFormulaT j L A B rate S t) t := by
  have h : 1-t ≠ 0 := (sub_pos.mpr ht).ne'
  have denom : B+(radius L t)^2 ≠ 0 := (add_pos_of_pos_of_nonneg hB (sq_nonneg _)).ne'
  have ds := (radius_hasDerivAt L t h).fun_pow 2
  have d := (ds.const_mul (2*A)).div (ds.const_add B) denom
  convert ((d.add ((StepPhase.chartJet_hasDerivAt valid 0 (by decide) t).const_mul rate)).const_mul (j : ℝ)) using 1
  · rfl
  · simp only [slopeFormulaT,sqT,pow_one]
    field_simp <;> ring

theorem slopeFormulaT_hasDerivAt (j : ℤ) (L A B rate : ℝ) (S : StepProfile) {edge t : ℝ}
    (valid : IsStepProfile S edge) (hB : 0 < B) (ht : t < 1) :
    HasDerivAt (slopeFormulaT j L A B rate S) (slopeFormulaTT j L A B rate S t) t := by
  have h : 1-t ≠ 0 := (sub_pos.mpr ht).ne'
  have denom : B+(radius L t)^2 ≠ 0 := (add_pos_of_pos_of_nonneg hB (sq_nonneg _)).ne'
  have dr := radius_hasDerivAt L t h
  have ds := (dr.fun_pow 2).const_add B
  have dw := ((dr.const_mul 2).mul (radiusT_hasDerivAt L t h)).const_mul (2*A*B)
  have d := dw.div (ds.fun_pow 2) (pow_ne_zero 2 denom)
  convert ((d.add ((StepPhase.chartJet_hasDerivAt valid 1 (by decide) t).const_mul rate)).const_mul (j : ℝ)) using 1
  · rfl
  · simp only [slopeFormulaTT,sqTT,sqT,Pi.mul_apply]
    field_simp <;> ring

end
end AlpogeBuckmaster.Translation.ProfileKey

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode ShiftEnclosure Breakdown Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation
open ProfileKey (slopeFormula slopeFormulaT slopeFormulaTT slopeFormula_hasDerivAt slopeFormulaT_hasDerivAt)
open Set Filter
open scoped Topology
noncomputable section

private abbrev stepWidth (c : Chart) := (StepPhase.Data c.stepCells c.stepDegree).shape.head!

def movedChartSlope (c : Chart) (rs : List Member) (w : Tensor (Data c rs))
    (q : Tensor (Vec c.parameters)) (j : ℤ) (o : Fin 3) (t : ℝ) : ℝ :=
  let L := (shapeParams c rs w).chartLength
  let A := packedEntry w 0 (stepWidth c)
  let B := packedEntry w 0 (stepWidth c+1)
  let rate := phaseRate (decodedPhaseRate c rs w) (fun i => q (vecCoord i))
  let S := StepPhase.decode c.stepCells c.stepDegree (stepData c rs w)
  (![slopeFormula j L A B rate S t, slopeFormulaT j L A B rate S t,
      slopeFormulaTT j L A B rate S t] : Fin 3 → ℝ) o

theorem movedChartSlope_eq (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (q : Tensor (Vec c.parameters)) (j : ℤ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    movedChartSlope c rs w.val q j 0 t = (j : ℝ)*phaseSlope (movedShapeParams c rs w.val q) t := by
  let L := (shapeParams c rs w.val).chartLength
  let R := ProfileKey.radius L t
  have hL : 0 < L := (shapeParams_valid c rs w).chartLength_pos
  have hR : 0 < R := div_pos (mul_pos hL ht.1) (sub_pos.mpr ht.2)
  have rchart : R/(R+L) = t := by
    have den := (add_pos hR hL).ne'
    have gap := (sub_pos.mpr ht.2).ne'
    apply (div_eq_iff den).mpr
    dsimp [R,ProfileKey.radius]
    field_simp <;> ring
  rw [phaseSlope]
  change movedChartSlope c rs w.val q j 0 t =
    (j : ℝ)*(2*R^2*deriv (movedShapeParams c rs w.val q).radialPhase (R^2))
  rw [(PressureShape.movedRadialPhase_hasDerivAt c rs w q (pow_pos hR 2)).deriv]
  unfold PressureShape.movedRadialPhaseDerivative
  change _ = (j : ℝ)*(2*R^2*(_ + _*((StepPhase.decode c.stepCells c.stepDegree
    (stepData c rs w.val)).eval (Real.sqrt (R^2)/(Real.sqrt (R^2)+L))/Real.sqrt (R^2)*
      (1/(2*Real.sqrt (R^2))))))
  rw [Real.sqrt_sq hR.le, rchart]
  dsimp [movedChartSlope, slopeFormula]
  rw [StepPhase.chartJet_zero]
  change (j : ℝ)*(2*_*R^2/(_+R^2)+_*_) = _
  have hB := denominator_pos c rs w
  field_simp [hR.ne', (add_pos_of_pos_of_nonneg hB (sq_nonneg R)).ne']

theorem movedChartSlope_hasDerivAt (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (q : Tensor (Vec c.parameters)) (j : ℤ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (fun u => (j : ℝ)*phaseSlope (movedShapeParams c rs w.val q) u)
      (movedChartSlope c rs w.val q j 1 t) t := by
  have formula : HasDerivAt (movedChartSlope c rs w.val q j 0)
      (movedChartSlope c rs w.val q j 1 t) t :=
    slopeFormula_hasDerivAt _ _ _ _ _ _ (StepPhase.isStepProfile (stepWitness c rs w))
      (denominator_pos c rs w) ht.2
  apply formula.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  exact (movedChartSlope_eq c rs w q j hu).symm

theorem movedChartSlope_deriv_hasDerivAt (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (q : Tensor (Vec c.parameters)) (j : ℤ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (deriv (fun u => (j : ℝ)*phaseSlope (movedShapeParams c rs w.val q) u))
      (movedChartSlope c rs w.val q j 2 t) t := by
  have formula : HasDerivAt (movedChartSlope c rs w.val q j 1)
      (movedChartSlope c rs w.val q j 2 t) t :=
    slopeFormulaT_hasDerivAt _ _ _ _ _ _ (StepPhase.isStepProfile (stepWitness c rs w))
      (denominator_pos c rs w) ht.2
  apply formula.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  exact (movedChartSlope_hasDerivAt c rs w q j hu).deriv

end
end AlpogeBuckmaster.Translation.ProfileField
