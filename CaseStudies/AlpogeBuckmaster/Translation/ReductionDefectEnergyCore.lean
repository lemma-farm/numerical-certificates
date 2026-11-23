import Translation.ReductionDefectEnergyView
import Translation.ReductionScalarsDefect

namespace AlpogeBuckmaster.Translation.ReductionDefectEnergy

open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.CellReduction.Instantiation MeasureTheory
open ReductionAdjoint (Layout)
open AdjointDefectEnclosure (sampleArgs)
open scoped ENNReal
noncomputable section

/-- Neither the scalar installation nor the norm budgets change the defect
computed by the original linked reduction. -/
theorem defect_eq_reduction (s : Layout n) (v : Tensor (ReductionScalarBudgets.Data s))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) C nE nM)
    (count : D.mesh.count = n) (B : ReductionEntries (parameters s)) :
    let u := ReductionScalarBudgets.baseData s v
    let r := ReductionAdjoint.reductionData s (ReductionScalars.baseData s u)
    let E := ReductionScalars.reductionAmbient s u D count
    (ReductionScalarBudgets.decodedData s v reps D count B).cert.defect =
      (ReductionCandidate.decodedData s.base.base r reps E
        (ReductionScalars.reductionAmbient_count s u D count) (ReductionScalars.reductionEntries s u B)).cert.defect := by
  let u := ReductionScalarBudgets.baseData s v
  have h := ReductionScalars.defect_shared s u reps D count B
  rw [ReductionScalars.coreData_eq] at h
  exact h

/-- With the actual finite defect program fixed, the remaining analytic
premise is its spatial almost-everywhere agreement with the linked reduction. -/
theorem defect_l2_of_reduction (s : Layout n) (w : (certificate s (defectProgram s)).witness)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) C nE nM)
    (count : D.mesh.count = n) (B : ReductionEntries (parameters s)) :
    let v := baseData s w.val
    let u := ReductionScalarBudgets.baseData s v
    let r := ReductionAdjoint.reductionData s (ReductionScalars.baseData s u)
    let d := (ReductionScalarBudgets.decodedData s v reps D count B).cert
    let c := (ReductionCandidate.decodedData s.base.base r reps (ReductionScalars.reductionAmbient s u D count)
      (ReductionScalars.reductionAmbient_count s u D count) (ReductionScalars.reductionEntries s u B)).cert
    (∀ q ∈ d.params, ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ᵐ y : Space ∂volume,
      WithLp.toLp 2 (fun i => (((OffsetEnclosure.defectProgram s.base.base).eval
        (sampleArgs r q σ y)).get .here (vecCoord i))) = c.defect q σ y) →
    ∀ q ∈ d.params, periodLIntegral (fun σ y => ‖d.defect q σ y‖^2) ≤ ENNReal.ofReal (d.defectBound q^2) := by
  intro v u r d c agrees
  have actual : d.defect = c.defect := defect_eq_reduction s v reps D count B
  have evaluates : Evaluates s (defectProgram s) w.val d := by
    intro q hq σ hσ
    filter_upwards [agrees q hq σ hσ] with y hy
    rw [defectProgram_eval, actual]
    exact hy
  exact defect_l2_of_witness s (defectProgram s) w reps D count B evaluates

end
end AlpogeBuckmaster.Translation.ReductionDefectEnergy
