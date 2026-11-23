import Certificate.AdjointDefectEnclosure
import Auxiliary.RadialTables
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode MeasureTheory Breakdown Breakdown.AdjointDefect
open private sumPositions lookup from NumericalCertificates.Real
open private withInputs inputRefs liftRefs withBound withVars restrictIndex scalarSlot from NumericalCertificates.DSL

noncomputable section

private def scalarCoord : Coord [] := fun i => Fin.elim0 i

set_option maxHeartbeats 750000

def freeArgs (weight dual : Fin k → ℝ) (cap ε : ℝ) :
    Tuple Tensor [Vec k,Vec k,R0,R0] :=
  .cons (fun u => weight (u 0)) (.cons (fun u => dual (u 0))
    (.cons (fun _ => cap) (.cons (fun _ => ε) .nil)))

private theorem real_gate (i j : Fin k) :
    (if Int.sub (i.val : ℤ) (j.val : ℤ) = 0 then (1 : ℝ) else 0) = if i = j then 1 else 0 := by
  change (if (i.val : ℤ) - j.val = 0 then (1 : ℝ) else 0) = _
  simp [sub_eq_zero, Fin.ext_iff]

private theorem free_eval (weight dual : Fin k → ℝ) (cap ε : ℝ) :
    let out := (freeBudget k).eval (freeArgs weight dual cap ε)
    out.get (.next .here) scalarCoord = cap + ε ∧
    out.get (.next (.next .here)) scalarCoord = cap^2 - (∑ i, weight i * dual i^2) + ε := by
  simp only [freeBudget, freeArgs, withInputs, inputRefs, liftRefs, withBound, withVars, restrictIndex,
    scalarSlot, TensorMap.eval, selectTensors, Tuple.get]
  dsimp only [Step.eval, sumPositions, selectTensors, Expr.eval, lookup, Tuple.get,
    HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, HMul.hMul, Mul.mul,
    HPow.hPow, OfNat.ofNat, isZero, indexEq, Expr.fromInteger, Expr.magnitude]
  simp only [Tuple.get, sumVector]
  simp [Coord, real_gate]
  change cap^2 - (∑ i : Fin k, ∑ j : Fin k, weight i * dual j^2 * (if i = j then 1 else 0)) + ε =
    cap^2 - (∑ i : Fin k, weight i * dual i^2) + ε
  simp [mul_ite]

private theorem output_free_positive (v : Tuple Tensor [Vec k,R0,R0]) :
    allPositive [[k],[],[]] v →
    (∀ i, 0 < v.get .here i) ∧ 0 < v.get (.next .here) scalarCoord ∧
    0 < v.get (.next (.next .here)) scalarCoord := by
  cases v with | cons _ v =>
  cases v with | cons _ v =>
  cases v with | cons _ v =>
  cases v
  intro h
  exact ⟨h.1, h.2.1 _, h.2.2.1 _⟩

theorem free_budget (weight dual : Fin k → ℝ) (cap : ℝ)
    (checks : ∀ ε > 0, allPositive [[k],[],[]] ((freeBudget k).eval (freeArgs weight dual cap ε))) :
    (∀ i, 0 < weight i) ∧ 0 ≤ cap ∧ ∑ i, weight i * dual i ^ 2 ≤ cap ^ 2 := by
  have pass (ε : ℝ) (he : 0 < ε) :
      (∀ i, 0 < weight i) ∧ 0 < cap + ε ∧ 0 < cap^2 - (∑ i, weight i * dual i^2) + ε := by
    obtain ⟨hw, hs, hm⟩ := output_free_positive _ (checks ε he)
    obtain ⟨sign, margin⟩ := free_eval weight dual cap ε
    exact ⟨fun i => hw (vecCoord i), sign ▸ hs, margin ▸ hm⟩
  exact ⟨(pass 1 zero_lt_one).1,
    (nonnegative_iff_positive_slack _).2 (fun ε he => (pass ε he).2.1),
    sub_nonneg.mp ((nonnegative_iff_positive_slack _).2 (fun ε he => (pass ε he).2.2))⟩

def pinArgs (coef : Fin k → ℝ) (cap ε : ℝ) : Tuple Tensor [Vec k,R0,R0] :=
  .cons (fun u => coef (u 0)) (.cons (fun _ => cap) (.cons (fun _ => ε) .nil))

private theorem pin_eval (coef : Fin k → ℝ) (cap ε : ℝ) :
    let out := (pinBudget k).eval (pinArgs coef cap ε)
    out.get .here scalarCoord = cap + ε ∧
    out.get (.next .here) scalarCoord = cap^2 - (∑ i, coef i^2) + ε := by
  simp only [pinBudget, pinArgs, withInputs, inputRefs, liftRefs, withBound, withVars,
    scalarSlot, TensorMap.eval, selectTensors, Tuple.get]
  dsimp only [Step.eval, sumPositions, selectTensors, Expr.eval, lookup, Tuple.get,
    HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, HPow.hPow, OfNat.ofNat, Expr.fromInteger]
  simp only [Tuple.get, sumVector]
  simp [Coord]
  rfl

private theorem output_pin_positive (v : Tuple Tensor [R0,R0]) :
    allPositive [[],[]] v → 0 < v.get .here scalarCoord ∧ 0 < v.get (.next .here) scalarCoord := by
  cases v with | cons _ v =>
  cases v with | cons _ v =>
  cases v
  intro h
  exact ⟨h.1 _, h.2.1 _⟩

theorem pin_budget (coef : Fin k → ℝ) (cap : ℝ)
    (checks : ∀ ε > 0, allPositive [[],[]] ((pinBudget k).eval (pinArgs coef cap ε))) :
    0 ≤ cap ∧ ∑ i, coef i ^ 2 ≤ cap ^ 2 := by
  have pass (ε : ℝ) (he : 0 < ε) : 0 < cap + ε ∧ 0 < cap^2 - (∑ i, coef i^2) + ε := by
    obtain ⟨hs, hm⟩ := output_pin_positive _ (checks ε he)
    obtain ⟨sign, margin⟩ := pin_eval coef cap ε
    exact ⟨sign ▸ hs, margin ▸ hm⟩
  exact ⟨(nonnegative_iff_positive_slack _).2 (fun ε he => (pass ε he).1),
    sub_nonneg.mp ((nonnegative_iff_positive_slack _).2 (fun ε he => (pass ε he).2))⟩

private theorem zero_azimuthal : AzimuthalBounded (fun _ _ => (0 : Space)) 0 := by
  refine ⟨le_rfl, aestronglyMeasurable_const, 0, Fin.elim0, Fin.elim0, Fin.elim0,
    Fin.elim0, ?_, (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), ?_, ?_⟩
  · intro a
    exact Fin.elim0 a
  · intro σ
    filter_upwards [] with y
    intro c
    simp [complexComponent]
  · simp

/-- The paper permits all of a dual field to be charged to its weighted
remainder. The zero azimuthal part has an empty finite support. -/
theorem dual_of_weighted (R : ℝ → Space → Space) (ρ : ℝ) (nonneg : 0 ≤ ρ)
    (meas : AEStronglyMeasurable (fun z : ℝ × Space => R z.1 z.2) volume)
    (energy : periodLIntegral (fun σ y => ‖y‖ ^ 2 * ‖R σ y‖ ^ 2) ≤ ENNReal.ofReal ((ρ / 2) ^ 2)) :
    DualBounded R ρ :=
  ⟨fun _ _ => 0, R, 0, ρ, fun _ _ => (zero_add _).symm, zero_azimuthal,
    ⟨nonneg, meas, energy⟩, by simp⟩

private theorem matSq_sum_smul_le (A : Fin k → Space →L[ℝ] Space) (c : Fin k → ℝ) :
    matSq (∑ l, c l • A l) ≤ (∑ l, c l ^ 2) * ∑ l, matSq (A l) := by
  unfold matSq
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k))), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [sum_apply, smul_apply]
  calc
    ‖∑ l, c l • A l (unitVector i)‖ ^ 2 ≤ (∑ l, ‖c l • A l (unitVector i)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ = (∑ l, |c l| * ‖A l (unitVector i)‖) ^ 2 := by simp [norm_smul]
    _ ≤ _ := by
      simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun l => |c l|) (fun l => ‖A l (unitVector i)‖)

private theorem period_const_mul (a : ℝ) (ha : 0 ≤ a) (f : ℝ → Space → ℝ) :
    periodLIntegral (fun σ y => a * f σ y) = ENNReal.ofReal a * periodLIntegral f := by
  unfold periodLIntegral
  simp_rw [ENNReal.ofReal_mul ha, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- A single Frobenius energy for the individual pin errors controls every
linear combination, including a zero coefficient vector. -/
theorem pin_round_of_energy (d : ExtendedCertificateData k) (r : AdjointDefectEntry k)
    (energy : periodLIntegral (fun σ y => ∑ l,
      matSq (d.pin l σ y - fderiv ℝ (r.pins.potential l σ) y)) ≤ ENNReal.ofReal (r.pinRound ^ 2))
    (c : Fin k → ℝ) :
    periodLIntegral (fun σ y => matSq (∑ l, c l • (d.pin l σ y - fderiv ℝ (r.pins.potential l σ) y))) ≤
      ENNReal.ofReal (r.pinRound ^ 2 * ∑ l, c l ^ 2) := by
  have hc : 0 ≤ ∑ l, c l ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ periodLIntegral (fun σ y => (∑ l, c l ^ 2) * ∑ l,
        matSq (d.pin l σ y - fderiv ℝ (r.pins.potential l σ) y)) := by
      unfold periodLIntegral
      exact lintegral_mono fun σ => lintegral_mono fun y => ENNReal.ofReal_le_ofReal
        (matSq_sum_smul_le (fun l => d.pin l σ y - fderiv ℝ (r.pins.potential l σ) y) c)
    _ ≤ _ := by
      rw [period_const_mul _ hc, mul_comm (r.pinRound^2), ENNReal.ofReal_mul hc]
      gcongr

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
