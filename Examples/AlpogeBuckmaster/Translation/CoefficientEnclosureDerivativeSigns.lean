import Translation.CoefficientEnclosureDerivatives
import Translation.WeightDerivativeBoundaryChart

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure
open Breakdown Breakdown.CertCell Breakdown.CertCell.Instance Breakdown.CertCell.TailBand
open Breakdown.CellCert.GivenFields
open WeightEnclosure (chartT_in_unit height_abs_le cellIndex_closedInterval)
noncomputable section

private theorem chartScalar_nonneg (P : ChartParams) (hL : 0 < P.L0) (S : ChartScalar)
    (valid : HasNonnegValues S) (y : Space) : 0 ≤ S.eval P y := by
  have ht := chartT_in_unit P hL y
  have hx := abs_le.mp (height_abs_le y)
  unfold ChartScalar.eval
  apply mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2.le) _)
  split
  · rename_i hy
    exact (valid _ _ ht.1 ht.2.le (div_nonneg hy (norm_nonneg y)) hx.2).1
  · rename_i hy
    exact (valid _ _ ht.1 ht.2.le (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
      (le_of_not_ge hy) (norm_nonneg y))) (neg_le.mp hx.1)).2

theorem stepDatum_nonneg (P : ChartParams) (hL : 0 < P.L0) (S : StepDatum)
    (valid : IsPositiveStep S) (y : Space) : 0 ≤ S.eval P y := by
  have ht := chartT_in_unit P hL y
  have hx := abs_le.mp (height_abs_le y)
  have hi := (cellIndex_closedInterval valid.1.t_sorted valid.1.t_first valid.1.t_last
    ⟨ht.1,ht.2.le⟩).1
  unfold StepDatum.eval
  apply mul_nonneg (zpow_nonneg (sub_nonneg.mpr ht.2.le) _)
  split
  · rename_i hy
    have hj := (cellIndex_closedInterval valid.1.x_sorted valid.1.x_first valid.1.x_last
      ⟨div_nonneg hy (norm_nonneg y),hx.2⟩).1
    exact (valid.2 _ _ hi hj).1.le
  · rename_i hy
    have hj := (cellIndex_closedInterval valid.1.x_sorted valid.1.x_first valid.1.x_last
      ⟨neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hy) (norm_nonneg y)),
      neg_le.mp hx.1⟩).1
    exact (valid.2 _ _ hi hj).2.le

private theorem sampledPieceSigns (W : WeightValues C e m) (valid : IsWeightValues W)
    (y : Space) (eps : Fin e → EpsPoint) (mu : Fin m → MuPoint)
    (eh : ∀ i, 0 ≤ (eps i).member ∧ (eps i).weight = (W.eps i).weight.eval W.chart y ∧
      (eps i).gradient = PieceWeights.wtGrad ((W.eps i).weight.eval W.chart) y ∧
      0 ≤ (eps i).speed ∧ (eps i).share1 = (W.eps i).share1.eval W.chart y)
    (mh : ∀ i, 0 ≤ (mu i).member ∧ (mu i).weight = (W.mu i).weight.eval W.chart y ∧
      (mu i).gradient = PieceWeights.wtGrad ((W.mu i).weight.eval W.chart) y ∧
      0 ≤ (mu i).speed ∧ (mu i).share = (W.mu i).share.eval W.chart y) :
    (∀ i, 0 ≤ (eps i).member ∧ 0 ≤ (eps i).weight ∧ 0 ≤ (eps i).gradient ∧
      0 ≤ (eps i).speed ∧ 0 ≤ (eps i).share1) ∧
    (∀ i, 0 ≤ (mu i).member ∧ 0 ≤ (mu i).weight ∧ 0 ≤ (mu i).gradient ∧
      0 ≤ (mu i).speed ∧ 0 ≤ (mu i).share) := by
  have hL := valid.chart_valid.L0_pos
  constructor
  · intro i
    obtain ⟨hm,hw,hg,hs,ha⟩ := eh i
    rw [hw,hg,ha]
    exact ⟨hm,chartScalar_nonneg W.chart hL _ (valid.eps_nonneg i) _,norm_nonneg _,
      hs,stepDatum_nonneg W.chart hL _ (valid.eps_steps i).1 _⟩
  · intro i
    obtain ⟨hm,hw,hg,hs,ha⟩ := mh i
    rw [hw,hg,ha]
    exact ⟨hm,chartScalar_nonneg W.chart hL _ (valid.mu_nonneg i) _,norm_nonneg _,
      hs,stepDatum_nonneg W.chart hL _ (valid.mu_steps i).1 _⟩

/-- The decoded weight and step checks supply every sign in the derivative
substitution except the nonnegativity of the two speed arrays. -/
theorem exactPointData_positive_of_weights (W : WeightValues C e m) (valid : IsWeightValues W)
    (epsFrame : Fin e → ℝ) (muFrame : Fin m → ℝ)
    (epsSpeed : Fin e → Space → ℝ) (muSpeed : Fin m → Space → ℝ)
    (P : ℝ) (h : HarmonicBounds) (wt : Space → ℝ)
    (az : ℕ) (ι : ℤ × ℤ) (p : ℝ × ℝ)
    (eSpeed : ∀ j, 0 ≤ epsSpeed j (planePoint p)) (mSpeed : ∀ j, 0 ≤ muSpeed j (planePoint p)) :
    PositivePieceData (exactPointData (W.pieces epsFrame muFrame epsSpeed muSpeed) P h wt az ι p) := by
  have indicator (P : Prop) : 0 ≤ ModeWeights.ind P := by
    unfold ModeWeights.ind
    split <;> norm_num
  let d := exactPointData (W.pieces epsFrame muFrame epsSpeed muSpeed) P h wt az ι p
  have signs := sampledPieceSigns W valid (planePoint p) d.eps d.mu
    (fun i => ⟨indicator _, rfl, rfl, eSpeed i, rfl⟩)
    (fun i => ⟨indicator _, rfl, rfl, mSpeed i, rfl⟩)
  exact ⟨signs.1, signs.2⟩

theorem lowPointData_positive_of_weights (W : WeightValues C e m) (valid : IsWeightValues W)
    (epsFrame : Fin e → ℝ) (muFrame : Fin m → ℝ)
    (epsSpeed : Fin e → Space → ℝ) (muSpeed : Fin m → Space → ℝ)
    (B : SetPieceBounds C e m) (h : HarmonicBounds) (wt : Space → ℝ) (p : ℝ × ℝ)
    (eSpeed : ∀ j, 0 ≤ epsSpeed j (planePoint p)) (mSpeed : ∀ j, 0 ≤ muSpeed j (planePoint p)) :
    PositivePieceData (lowPointData B (W.pieces epsFrame muFrame epsSpeed muSpeed) h wt p) := by
  have indicator (b : Bool) : 0 ≤ bit b := by cases b <;> norm_num [bit]
  let d := lowPointData B (W.pieces epsFrame muFrame epsSpeed muSpeed) h wt p
  have signs := sampledPieceSigns W valid (planePoint p) d.eps d.mu
    (fun i => ⟨indicator _, rfl, rfl, eSpeed i, rfl⟩)
    (fun i => ⟨indicator _, rfl, rfl, mSpeed i, rfl⟩)
  exact ⟨signs.1, signs.2⟩

end
end AlpogeBuckmaster.Translation.CoefficientEnclosure
