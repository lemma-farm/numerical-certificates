import Translation.MovedSlopeFormula

namespace AlpogeBuckmaster.Translation.StepPhase
open NumericalCertificates RealNode Breakdown.CellReduction.Instantiation
open Breakdown.CellCert.GivenFields (cellCount)
open Polynomial Set
noncomputable section

private theorem continuous_counted_piece (bs : List ℝ) (sorted : bs.Pairwise (· < ·))
    (g : ℕ → ℝ → ℝ) (cg : ∀ i, Continuous (g i))
    (join : ∀ i (hi : i < bs.length), g i bs[i] = g (i+1) bs[i]) :
    Continuous (fun y => g ((bs.filter (fun b => decide (b ≤ y))).length) y) := by
  induction bs generalizing g with
  | nil => simpa using cg 0
  | cons b bs ih =>
    obtain ⟨small, sorted⟩ := List.pairwise_cons.mp sorted
    let count (y : ℝ) := (bs.filter (fun c => decide (c ≤ y))).length
    have zero (y : ℝ) (hy : y ≤ b) : count y = 0 := by
      simp only [count, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro c hc
      simp [(hy.trans_lt (small c hc)).not_ge]
    have select (y : ℝ) : ((b::bs).filter (fun c => decide (c ≤ y))).length =
        if b ≤ y then count y+1 else count y := by
      by_cases h : b ≤ y <;> simp [h,count]
    have split (y : ℝ) : g (((b::bs).filter (fun c => decide (c ≤ y))).length) y =
        if y ≤ b then g 0 y else g (count y+1) y := by
      rw [select]
      rcases lt_trichotomy y b with h|rfl|h
      · simp [h.le, h.not_ge, zero y h.le]
      · rw [if_pos le_rfl, if_pos le_rfl, zero y le_rfl]
        exact (join 0 (by simp)).symm
      · simp [h.le, h.not_ge]
    simp_rw [split]
    have tail := ih sorted (fun i => g (i+1)) (fun i => cg (i+1))
      (fun i hi => join (i+1) (by simpa using hi))
    apply Continuous.if_le (cg 0) tail continuous_id continuous_const
    intro y e
    change y = b at e
    subst y
    change g 0 b = g (count b+1) b
    rw [zero b le_rfl]
    exact join 0 (by simp)

theorem chartJet_contDiff_two {S : StepProfile} {edge : ℝ} (valid : IsStepProfile S edge) :
    ContDiff ℝ 2 S.eval := by
  have first (t : ℝ) : HasDerivAt S.eval (chartJet S 1 t) t :=
    chartJet_hasDerivAt valid 0 (by decide) t
  have second (t : ℝ) : HasDerivAt (chartJet S 1) (chartJet S 2 t) t :=
    chartJet_hasDerivAt valid 1 (by decide) t
  rw [show (2 : WithTop ℕ∞) = 1+1 by rfl, contDiff_succ_iff_deriv]
  rw [show deriv S.eval = chartJet S 1 from funext (fun t => (first t).deriv),contDiff_one_iff_deriv]
  rw [show deriv (chartJet S 1) = chartJet S 2 from funext (fun t => (second t).deriv)]
  refine ⟨fun t => (first t).differentiableAt, by norm_num, fun t => (second t).differentiableAt, ?_⟩
  let bs := (S.breaks.drop 1).dropLast
  let f (i : ℕ) (x : ℝ) := (derivative^[2] (S.piece i)).eval x
  have sub : bs.Sublist S.breaks := (List.dropLast_sublist _).trans (List.drop_sublist _ _)
  apply continuous_counted_piece bs (valid.sorted.sublist sub) f
    (fun i => (derivative^[2] (S.piece i)).continuous)
  intro i hi
  have bound : i+1 < cellCount S.breaks := by
    simp only [bs, cellCount, List.length_dropLast, List.length_drop] at hi ⊢
    omega
  have knot : bs[i] = S.breaks.getD (i+1) 0 := by
    rw [List.getD_eq_getElem _ _ (by unfold cellCount at bound; omega)]
    simp only [bs, List.getElem_dropLast, List.getElem_drop, Nat.add_comm 1 i]
  rw [knot]
  exact valid.joins (i+1) (by omega) bound 2 le_rfl

end
end AlpogeBuckmaster.Translation.StepPhase

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode ShiftEnclosure Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation
open private radius from Translation.MovedSlopeFormula
open ProfileKey (slopeFormula)
open Set Filter
open scoped Topology
noncomputable section

private abbrev stepWidth (c : Chart) := (StepPhase.Data c.stepCells c.stepDegree).shape.head!

theorem movedChartSlope_contDiffAt (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (q : Tensor (Vec c.parameters)) (j : ℤ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ContDiffAt ℝ 2 (movedChartSlope c rs w.val q j 0) t := by
  let L := (shapeParams c rs w.val).chartLength
  let A := packedEntry w.val 0 (stepWidth c)
  let B := packedEntry w.val 0 (stepWidth c+1)
  let rate := phaseRate (decodedPhaseRate c rs w.val) (fun i => q (vecCoord i))
  let S := StepPhase.decode c.stepCells c.stepDegree (stepData c rs w.val)
  have rt : ContDiffAt ℝ 2 (radius L) t := by
    unfold radius
    apply ContDiffAt.div
    · fun_prop
    · fun_prop
    · exact (sub_pos.mpr ht.2).ne'
  have sq := rt.pow 2
  have base := (contDiffAt_const (c := 2*A)).mul sq
  have den := (contDiffAt_const (c := B)).add sq
  have nz : B+(radius L t)^2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (denominator_pos c rs w) (sq_nonneg _)).ne'
  have step : ContDiffAt ℝ 2 S.eval t :=
    (StepPhase.chartJet_contDiff_two (StepPhase.isStepProfile (stepWitness c rs w))).contDiffAt
  exact contDiffAt_const.mul ((base.div den nz).add ((contDiffAt_const (c := rate)).mul step))

theorem movedPhaseSlope_contDiffAt (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (q : Tensor (Vec c.parameters)) (j : ℤ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ContDiffAt ℝ 2 (fun u => (j : ℝ)*phaseSlope (movedShapeParams c rs w.val q) u) t := by
  apply (movedChartSlope_contDiffAt c rs w q j ht).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  exact (movedChartSlope_eq c rs w q j hu).symm

end
end AlpogeBuckmaster.Translation.ProfileField
