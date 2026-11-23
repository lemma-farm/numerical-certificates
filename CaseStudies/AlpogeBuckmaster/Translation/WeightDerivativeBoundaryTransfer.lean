import Translation.WeightDerivativeBoundaryChart
import Translation.WeightDerivativeCell

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open Breakdown Breakdown.CellCert.GivenFields Breakdown.CertCell.Instance
open Filter Set
open scoped ContDiff Topology

noncomputable section

abbrev ScalarCellIndex (S : ChartScalar) :=
  Σ upper : Bool, Fin (cellCount (if upper then S.upper else S.lower).mesh.tBreaks) ×
    Fin (cellCount (if upper then S.upper else S.lower).mesh.xBreaks)

def ScalarCellIndex.jet {S : ChartScalar} (b : ScalarCellIndex S) (P : ChartParams) : ScalarJet :=
  scalarCell P S b.1 b.2.1.val b.2.2.val

def ScalarCellIndex.InClosure {S : ChartScalar} (b : ScalarCellIndex S)
    (P : ChartParams) (y : Space) : Prop :=
  let m := (if b.1 then S.upper else S.lower).mesh
  0 ≤ (if b.1 then y 2 else -y 2) ∧
    chartT P y ∈ Icc (m.tBreaks.getD b.2.1.val 0) (m.tBreaks.getD (b.2.1.val+1) 0) ∧
    (heightJet b.1).value y ∈ Icc (m.xBreaks.getD b.2.2.val 0) (m.xBreaks.getD (b.2.2.val+1) 0)

private def agreement {S : ChartScalar} (P : ChartParams) (b : ScalarCellIndex S) : Set Space :=
  {y | b.InClosure P y ∧ S.eval P y = (b.jet P).value y}

theorem selectedHeight_mem_unit (y : Space) : selectedHeight y ∈ Icc 0 1 := by
  rw [selectedHeight, heightJet_value]
  have h := height_abs_le y
  by_cases hy : 0 ≤ y 2
  · simpa [upperSide, hy] using
      (show heightRatio y ∈ Icc 0 1 from ⟨div_nonneg hy (norm_nonneg _), (le_abs_self _).trans h⟩)
  · have hneg : 0 ≤ -heightRatio y := by
      rw [heightRatio, ← neg_div]
      exact div_nonneg (neg_nonneg.mpr (le_of_not_ge hy)) (norm_nonneg _)
    simpa [upperSide, hy] using
      (show -heightRatio y ∈ Icc 0 1 from ⟨hneg, (neg_le_abs _).trans h⟩)

private theorem scalarBranch_cover {S : ChartScalar} (hS : IsJoinedScalar n S)
    {P : ChartParams} (hL : 0 < P.L0) (y : Space) : ∃ b, y ∈ agreement (S := S) P b := by
  let upper := upperSide y
  let V : Spline := if upper then S.upper else S.lower
  let x := (heightJet upper).value y
  have sign : 0 ≤ (if upper then y 2 else -y 2) := by
    by_cases hy : 0 ≤ y 2
    · simp [upper, upperSide, hy]
    · simpa [upper, upperSide, hy] using neg_nonneg.mpr (le_of_not_ge hy)
  have hm : IsTensorMesh V.mesh := by
    dsimp only [V]
    split
    · exact hS.upper.mesh
    · exact hS.lower.mesh
  have hrad := chartT_in_unit P hL y
  have hx : x ∈ Icc 0 1 := selectedHeight_mem_unit y
  let i := cellIndex V.mesh.tBreaks (chartT P y)
  let j := cellIndex V.mesh.xBreaks x
  obtain ⟨hi, hbt⟩ := cellIndex_closedInterval hm.t_sorted hm.t_first hm.t_last ⟨hrad.1, hrad.2.le⟩
  obtain ⟨hj, hbx⟩ := cellIndex_closedInterval hm.x_sorted hm.x_first hm.x_last hx
  refine ⟨⟨upper, ⟨i, hi⟩, ⟨j, hj⟩⟩, ⟨sign, hbt, hbx⟩, ?_⟩
  exact (selectedCell_value P S y).symm

private theorem incident_of_agreement {P : ChartParams} (hL : 0 < P.L0) {S : ChartScalar}
    {b : ScalarCellIndex S} {y : Space} (hy : y ≠ 0) (hb : y ∈ closure (agreement P b)) :
    b.InClosure P y := by
  have hfreq := mem_closure_iff_frequently.mp hb
  have hsign : ContinuousAt (fun z : Space => if b.1 then z 2 else -z 2) y := by
    by_cases h : b.1 = true
    · simpa [h] using coord2_continuous.continuousAt (x := y)
    · simpa [h] using coord2_continuous.neg.continuousAt (x := y)
  have hx := ((heightJet_sound b.1).smooth y hy).continuousAt
  have ht := (chartT_continuous P hL).continuousAt (x := y)
  exact ⟨isClosed_Ici.mem_of_frequently_of_tendsto (hfreq.mono fun z hz => hz.1.1) hsign,
    isClosed_Icc.mem_of_frequently_of_tendsto (hfreq.mono fun z hz => hz.1.2.1) ht,
    isClosed_Icc.mem_of_frequently_of_tendsto (hfreq.mono fun z hz => hz.1.2.2) hx⟩

/-- At a nonzero point only an incident closed cell can supply the derivative.
The total Fréchet derivative is zero when the paper scalar is nondifferentiable. -/
theorem scalarEval_fderiv_at_incident_cell {P : ChartParams} (hL : 0 < P.L0) {S : ChartScalar}
    (hS : IsJoinedScalar n S) {y : Space} (hy : y ≠ 0) :
    fderiv ℝ (S.eval P) y = 0 ∨ ∃ b : ScalarCellIndex S, b.InClosure P y ∧
      fderiv ℝ (S.eval P) y = fderiv ℝ (b.jet P).value y := by
  by_cases hf : DifferentiableAt ℝ (S.eval P) y
  · right
    obtain ⟨b, hb, heq⟩ := fderiv_eq_of_finite_branches (s := agreement P) (g := fun b => (b.jet P).value) hf
      (fun b => ((scalarCell_sound _ _ _ _ _ hL).smooth y hy).differentiableAt (by decide))
      (Eventually.of_forall (scalarBranch_cover hS hL)) (fun _ _ hz => hz.2)
    exact ⟨b, incident_of_agreement hL hy hb, heq⟩
  · exact Or.inl (fderiv_zero_of_not_differentiableAt hf)

/-- All derivatives through order two are realized by the same incident closed
cell, including axis, plane and knot points of nonzero radius. -/
theorem scalarEval_derivatives_at_incident_cell {P : ChartParams} (hL : 0 < P.L0) {S : ChartScalar}
    (hS : IsJoinedScalar n S) {y : Space} (hy : y ≠ 0) (hf : ContDiffAt ℝ 2 (S.eval P) y) :
    ∃ b : ScalarCellIndex S, b.InClosure P y ∧ S.eval P y = (b.jet P).value y ∧
      fderiv ℝ (S.eval P) y = fderiv ℝ (b.jet P).value y ∧
      iteratedFDeriv ℝ 2 (S.eval P) y = iteratedFDeriv ℝ 2 (b.jet P).value y := by
  obtain ⟨b, hb, hd, hdd⟩ := secondFDeriv_eq_of_finite_branches (s := agreement P) (g := fun b => (b.jet P).value) hf
    (fun b => (scalarCell_sound _ _ _ _ _ hL).smooth y hy)
    (Eventually.of_forall (scalarBranch_cover hS hL)) (fun _ _ hz => hz.2)
  exact ⟨b, incident_of_agreement hL hy hb,
    tendsto_nhds_unique_of_frequently_eq hf.continuousAt
      ((scalarCell_sound _ _ _ _ _ hL).smooth y hy).continuousAt
      ((mem_closure_iff_frequently.mp hb).mono fun _ hz => hz.2), hd, hdd⟩

end
end AlpogeBuckmaster.Translation.WeightEnclosure
