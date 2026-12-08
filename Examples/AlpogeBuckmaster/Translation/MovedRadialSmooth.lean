import Translation.StepProfileJet
import Translation.PressureEvaluationPhase

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation
open scoped Topology
noncomputable section

/-- The decoded moving phase has two continuous derivatives at every
positive squared radius, including across the step joins. -/
theorem movedRadialPhase_contDiffAt (c : Chart) (rs : List Member)
    (w : (certificate c rs).witness) (q : Tensor (Vec c.parameters)) {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ 2 (movedShapeParams c rs w.val q).radialPhase s := by
  obtain ⟨δ,hδ,h⟩ := (shapeParams_valid c rs w).phase.smooth
  have base : ContDiffAt ℝ 2 (shapeParams c rs w.val).radialPhase s :=
    (h.contDiffAt (Ioi_mem_nhds (by linarith : -δ < s))).of_le (by norm_num)
  have step := StepPhase.stepPhase_contDiffAt (stepWitness c rs w) hs
  exact base.add ((contDiffAt_const (c := phaseRate (decodedPhaseRate c rs w.val) (fun i => q (vecCoord i)))).mul step)

end
end AlpogeBuckmaster.Translation.ProfileField
