import Certificate.DefectL2
import Translation.OffsetEnclosure

namespace AlpogeBuckmaster.Translation.DefectL2
open NumericalCertificates Breakdown MeasureTheory
open private sumPositions lookup from NumericalCertificates.Real
open private withInputs inputRefs liftRefs withBound withVars scalarSlot from NumericalCertificates.DSL
open scoped ENNReal

noncomputable section

private def scalar (x : ℝ) : Tensor R0 := fun _ => x
private def scalarCoord : Coord [] := fun i => Fin.elim0 i

def budgetArgs (r height exterior bound ε : ℝ) : Tuple Tensor [R0, R0, R0, R0, R0] :=
  .cons (scalar r) (.cons (scalar height) (.cons (scalar exterior) (.cons (scalar bound)
    (.cons (scalar ε) .nil))))

def sampleAt (f : Space) (height ε : ℝ) : ℝ :=
  ((ActuatorEnergy.sample.eval (.cons (ShiftEnclosure.vectorTensor f)
    (.cons (scalar height) (.cons (scalar ε) .nil)))).get .here) scalarCoord

/-- The interior tests use the actual defect and the same bound as the paper's
clause. The exterior cost is shared with the separate tail certificate. -/
structure Checks (d : ExtendedCertificateData k) (r far : ℝ) where
  height : (Fin k → ℝ) → ℝ
  pointwise : ∀ q ∈ d.params, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ∀ y ∈ Metric.closedBall (0 : Space) r, ∀ ε > 0, 0 < sampleAt (d.defect q t y) (height q) ε
  cost : ∀ q ∈ d.params, ∀ ε > 0,
    allPositive [[], [], []] (budget.eval (budgetArgs r (height q) far (d.defectBound q) ε))

local macro "expand_defect_map" : tactic =>
  `(tactic| simp only [withInputs, inputRefs, liftRefs, withBound, withVars, scalarSlot,
    TensorMap.eval, Step.eval, selectTensors, Tuple.get, sumPositions, lookup, Expr.eval, scalar])

private theorem scalar_sum (f : Coord [] → ℝ) : (∑ i : Coord [], f i) = f scalarCoord := by
  simp [Coord]
  exact congrArg f (funext fun j => Fin.elim0 j)

private theorem sampleAt_eval (f : Space) (height ε : ℝ) :
    sampleAt f height ε = height ^ 2 - ‖f‖ ^ 2 + ε := by
  unfold sampleAt ActuatorEnergy.sample
  expand_defect_map
  simp only [scalar_sum]
  change height ^ 2 - (∑ j : Coord [3], f (j 0) ^ 2) + ε = _
  rw [EuclideanSpace.real_norm_sq_eq, sumVector]
  rfl

private theorem budget_eval (r h far b ε : ℝ) :
    budget.eval (budgetArgs r h far b ε) =
      .cons (scalar (h + ε)) (.cons (scalar (b + ε))
        (.cons (scalar (b ^ 2 - (r ^ 3 * (Real.pi * 4 / 3) * h ^ 2 + far ^ 2) + ε)) .nil)) := by
  unfold budgetArgs budget
  expand_defect_map
  simp only [Tuple.cons.injEq, scalar_sum]
  refine ⟨rfl, rfl, ?_, trivial⟩
  funext u
  change b ^ 2 - (r ^ 3 * (Real.pi * ((4 : ℤ) : ℝ) / ((3 : ℤ) : ℝ)) * h ^ 2 + far ^ 2) + ε = _
  norm_num [scalar]

theorem Checks.cost_bounds {d : ExtendedCertificateData k} {r far : ℝ}
    (h : Checks d r far) {q : Fin k → ℝ} (hq : q ∈ d.params) :
    0 ≤ h.height q ∧ 0 ≤ d.defectBound q ∧
      r ^ 3 * (Real.pi * 4 / 3) * h.height q ^ 2 + far ^ 2 ≤ d.defectBound q ^ 2 := by
  have pass (ε : ℝ) (hε : 0 < ε) :
      0 < h.height q + ε ∧ 0 < d.defectBound q + ε ∧
        0 < d.defectBound q ^ 2 -
          (r ^ 3 * (Real.pi * 4 / 3) * h.height q ^ 2 + far ^ 2) + ε := by
    have test := h.cost q hq ε hε
    rw [budget_eval] at test
    exact ⟨test.1 scalarCoord, test.2.1 scalarCoord, test.2.2.1 scalarCoord⟩
  exact ⟨(nonnegative_iff_positive_slack _).2 (fun ε hε => (pass ε hε).1),
    (nonnegative_iff_positive_slack _).2 (fun ε hε => (pass ε hε).2.1),
    sub_nonneg.mp ((nonnegative_iff_positive_slack _).2 fun ε hε => (pass ε hε).2.2)⟩

private theorem Checks.normSq_le {d : ExtendedCertificateData k} {r far : ℝ}
    (h : Checks d r far) {q : Fin k → ℝ} (hq : q ∈ d.params) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {y : Space} (hy : y ∈ Metric.closedBall (0 : Space) r) :
    ‖d.defect q t y‖ ^ 2 ≤ h.height q ^ 2 := by
  apply sub_nonneg.mp
  apply (nonnegative_iff_positive_slack _).2
  intro ε hε
  simpa only [sampleAt_eval] using h.pointwise q hq t ht y hy ε hε

/-- Combine the actual interior samples and exterior decay test at the shared radius. -/
theorem defect_l2_of_checks {d : ExtendedCertificateData k} {r far : ℝ}
    (interior : Checks d r far)
    (exterior : OffsetEnclosure.TailChecks d.params r far d.defect) (hr : 0 < r) :
    ∀ q ∈ d.params, periodLIntegral (fun t y => ‖d.defect q t y‖ ^ 2) ≤
      ENNReal.ofReal (d.defectBound q ^ 2) := by
  intro q hq
  let ball := Metric.closedBall (0 : Space) r
  let volumeBall := r ^ 3 * (Real.pi * 4 / 3)
  let charge := ENNReal.ofReal (volumeBall * interior.height q ^ 2)
  let tail := fun t (y : Space) => if r < ‖y‖ then ‖d.defect q t y‖ ^ 2 else 0
  have hV : 0 ≤ volumeBall := by dsimp [volumeBall]; positivity
  have ballVolume : volume ball = ENNReal.ofReal volumeBall := by
    rw [EuclideanSpace.volume_closedBall_fin_three, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow hr.le]
  have spatial (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (∫⁻ y, ENNReal.ofReal (‖d.defect q t y‖ ^ 2)) ≤
        charge + ∫⁻ y, ENNReal.ofReal (tail t y) := by
    let cap : Space → ℝ≥0∞ := ball.indicator (fun _ => ENNReal.ofReal (interior.height q ^ 2))
    have hcap : Measurable cap := measurable_const.indicator Metric.isClosed_closedBall.measurableSet
    calc
      _ ≤ ∫⁻ y, cap y + ENNReal.ofReal (tail t y) := by
        apply lintegral_mono
        intro y
        by_cases hy : y ∈ ball
        · have hnorm : ‖y‖ ≤ r := by
            simpa [ball, Metric.mem_closedBall, dist_zero_right] using hy
          simpa [cap, tail, hy, not_lt_of_ge hnorm] using
            ENNReal.ofReal_le_ofReal (interior.normSq_le hq ht hy)
        · have hnorm : r < ‖y‖ := by
            simpa [ball, Metric.mem_closedBall, dist_zero_right] using hy
          simp [cap, tail, hy, hnorm]
      _ = _ := by
        rw [lintegral_add_left hcap]
        dsimp [cap, charge]
        rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet, ballVolume,
          ENNReal.ofReal_mul hV, mul_comm]
  have time : periodLIntegral (fun t y => ‖d.defect q t y‖ ^ 2) ≤
      charge + periodLIntegral tail := by
    unfold periodLIntegral
    calc
      _ ≤ ∫⁻ t in Set.Icc (0 : ℝ) 1, (charge + ∫⁻ y, ENNReal.ofReal (tail t y)) :=
        setLIntegral_mono' measurableSet_Icc spatial
      _ = _ := by rw [lintegral_add_left measurable_const]; simp [Real.volume_Icc]
  calc
    _ ≤ charge + periodLIntegral tail := time
    _ ≤ charge + ENNReal.ofReal (far ^ 2) :=
      add_le_add_right (exterior.exterior_energy hr hq) charge
    _ = ENNReal.ofReal (volumeBall * interior.height q ^ 2 + far ^ 2) :=
      (ENNReal.ofReal_add (mul_nonneg hV (sq_nonneg _)) (sq_nonneg _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (interior.cost_bounds hq).2.2

end
end AlpogeBuckmaster.Translation.DefectL2
