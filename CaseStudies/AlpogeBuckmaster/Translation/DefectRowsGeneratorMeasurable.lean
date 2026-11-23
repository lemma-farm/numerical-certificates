import Translation.DefectRowsGeneratorPairing
import Translation.AdjointDefectDensity
import Translation.OffsetPairingIntegrability
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

namespace AlpogeBuckmaster.Translation.DefectRows
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open MeasureTheory Set
open ShiftEnclosure (vectorTensor)
noncomputable section

private theorem coord_measurable (i : Fin 3) : Measurable (fun y : Space => y i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable

private theorem radius_measurable : Measurable CellCert.CellAnalysis.cylRadius :=
  (((coord_measurable 0).pow_const 2).add ((coord_measurable 1).pow_const 2)).sqrt

private theorem solid_measurable (K : CellBox) : MeasurableSet K.solid :=
  (measurableSet_le measurable_const radius_measurable).inter
    ((measurableSet_le radius_measurable measurable_const).inter
      ((measurableSet_le measurable_const (coord_measurable 2).abs).inter
        (measurableSet_le (coord_measurable 2).abs measurable_const)))

private theorem angle_measurable : Measurable pointAngle :=
  Complex.measurable_arg.comp ((Complex.measurable_ofReal.comp (coord_measurable 0)).add
    ((Complex.measurable_ofReal.comp (coord_measurable 1)).mul_const Complex.I))

private theorem plane_measurable : Measurable pointPlane :=
  radius_measurable.prodMk (coord_measurable 2)

private theorem continuous_frame (a : Fin 3) : Continuous (fun t => Breakdown.CertCell.frameUnit t a) := by
  change Continuous (fun t => WithLp.toLp 2 (WithLp.ofLp (Breakdown.CertCell.frameUnit t a)))
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  change Continuous (fun t => Breakdown.CertCell.frameUnit t a i)
  fin_cases a <;> fin_cases i <;>
    norm_num [Breakdown.CertCell.frameUnit, radialUnit, angularUnit, axialUnit] <;> fun_prop

private theorem measurable_planeValue (F : CellVecField n) (box : Fin n → CellBox)
    (K : Fin n) (ι : ℤ × ℤ) (a : Fin 3) : Measurable (F.planeValue box K ι a) := by
  unfold CellVecField.planeValue labelValueAt
  refine Measurable.ite (measurableSet_le measurable_const measurable_snd) ?_ ?_
  · apply Continuous.measurable
    fun_prop [CellPoly.eval, CellBox.refR, CellBox.refZ]
  · apply Continuous.measurable
    fun_prop [CellPoly.eval, CellBox.refR, CellBox.refZ]

/-- The compact cell generator is jointly measurable including the axis,
the reflection plane, and cell boundaries. -/
theorem generator_measurable (D : CellLayerData k C nE nM) (a : Fin D.cert.rowCount) :
    Measurable fun p : ℝ × Space => D.rows.generatorField D.mesh.box D.azimuthOrder a p.1 p.2 := by
  let F := D.rows.generator a
  unfold RowValues.generatorField CellVecField.field
  apply Finset.measurable_sum _
  intro K _
  change Measurable ((Prod.snd ⁻¹' (D.mesh.box K).solid).indicator
    (fun p : ℝ × Space => ∑ ι ∈ F.labels K, ∑ j : Fin 3,
      (labelPhase D.azimuthOrder ι p.1 (pointAngle p.2) *
        F.planeValue D.mesh.box K ι j (pointPlane p.2)).re • Breakdown.CertCell.frameUnit (pointAngle p.2) j))
  refine Measurable.indicator ?_ (measurable_snd (solid_measurable _))
  apply Finset.measurable_sum _
  intro ι _
  apply Finset.measurable_sum _
  intro j _
  have angle := angle_measurable.comp (measurable_snd : Measurable (Prod.snd : ℝ × Space → Space))
  have phase : Continuous (fun p : ℝ × ℝ => labelPhase D.azimuthOrder ι p.1 p.2) := by
    unfold labelPhase
    fun_prop
  exact (Complex.continuous_re.measurable.comp
    ((phase.measurable.comp (measurable_fst.prodMk angle)).mul
      ((measurable_planeValue F D.mesh.box K ι j).comp (plane_measurable.comp measurable_snd)))).smul
    ((continuous_frame j).measurable.comp angle)

/-- The normalized row path needs only the point and cost residuals for a
jointly measurable defect evaluator. -/
def generatorPairingChecks_of_measurable (D : CellLayerData k C nE nM) {F : ℝ → Space → Space}
    (meas : Measurable fun p : ℝ × Space => F p.1 p.2)
    (a : Fin D.cert.rowCount) (c : Tensor (CellIntegral.Coeff degree)) (error cap : ℝ)
    (point : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Metric.closedBall (0 : Space) (meshRadius D.mesh),
      ∀ ε > 0, 0 < OffsetEnclosure.pairingAt c t (vectorTensor (F t y))
        (vectorTensor (D.rows.generatorField D.mesh.box D.azimuthOrder a t y)) error ε)
    (cost : ∀ ε > 0, 0 < OffsetEnclosure.pairingCost c (meshRadius D.mesh) 0 error cap ε) :
    OffsetEnclosure.PairingChecks degree (meshRadius D.mesh) 0 cap F
      (D.rows.generatorField D.mesh.box D.azimuthOrder a) :=
  OffsetEnclosure.PairingChecks.of_measurable c error (meas.inner (generator_measurable D a)) point cost

end
end AlpogeBuckmaster.Translation.DefectRows
