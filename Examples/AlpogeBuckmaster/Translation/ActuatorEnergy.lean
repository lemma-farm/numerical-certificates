import Certificate.ActuatorEnergy
import Translation.ActuatorEnergySupport
import Translation.DecodedProfileEval
import Auxiliary.ShiftPoints
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.ActuatorEnergy
open NumericalCertificates RealNode
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellLayerSystem
open Breakdown.CellReduction.Instantiation
open MeasureTheory
open scoped ENNReal
open private sumPositions lookup from NumericalCertificates.Real
open private withInputs inputRefs liftRefs withBound withVars restrictIndex scalarSlot from NumericalCertificates.DSL
open private one read_radius from Translation.ActuatorSupport

noncomputable section

private def scalar (x : ℝ) : Tensor R0 := fun _ => x
private def scalarCoord : Coord [] := fun i => Fin.elim0 i

def budgetArgs (height : Tensor (Vec k)) (r b ε : ℝ) :
    Tuple Tensor [Vec k, R0, R0, R0] :=
  .cons height (.cons (scalar r) (.cons (scalar b) (.cons (scalar ε) .nil)))

/-- The raw sample residual takes the actual Cartesian field value as input. -/
def sampleAt (v : Space) (height ε : ℝ) : ℝ :=
  ((sample.eval (.cons (ShiftEnclosure.vectorTensor v)
    (.cons (scalar height) (.cons (scalar ε) .nil)))).get .here) scalarCoord

/-- The universal tests use the actual fields, on the full closed support ball. -/
def Samples (H : ℝ) (height : Tensor (Vec k)) (F : Fin k → ℝ → Space → Space) : Prop :=
  ∀ i t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ y ∈ Metric.closedBall (0 : Space) H,
    ∀ ε > 0, 0 < sampleAt (F i t y) (height (vecCoord i)) ε

/-- A finite budget and universal point tests share one vector of height caps. -/
structure Checks (H bound : ℝ) (F : Fin k → ℝ → Space → Space) where
  height : Tensor (Vec k)
  budget_pass : ∀ ε > 0, allPositive [[], []] ((budget k).eval (budgetArgs height H bound ε))
  samples : Samples H height F

local macro "expand_energy_map" : tactic =>
  `(tactic| simp only [withInputs, inputRefs, liftRefs, withBound, withVars, scalarSlot,
    TensorMap.eval, Step.eval, selectTensors, Tuple.get, sumPositions, lookup, Expr.eval, scalar])

private theorem scalar_sum (g : Coord [] → ℝ) : (∑ i : Coord [], g i) = g scalarCoord := by
  simp [Coord]
  exact congrArg g (funext fun j => Fin.elim0 j)

private theorem sampleAt_eval (v : Space) (height ε : ℝ) :
    sampleAt v height ε = height ^ 2 - ‖v‖ ^ 2 + ε := by
  unfold sampleAt sample
  expand_energy_map
  simp only [scalar_sum]
  change height ^ 2 - (∑ j : Coord [3], v (j 0) ^ 2) + ε = _
  rw [EuclideanSpace.real_norm_sq_eq, sumVector]
  rfl

private theorem budget_eval (height : Tensor (Vec k)) (r b ε : ℝ) :
    (budget k).eval (budgetArgs height r b ε) =
      .cons (scalar (r + ε)) (.cons
        (scalar (b ^ 2 - (r ^ 3 * (Real.pi * 4 / 3)) * ∑ i : Fin k, height (vecCoord i) ^ 2 + ε)) .nil) := by
  unfold budgetArgs budget
  expand_energy_map
  simp only [Tuple.cons.injEq, scalar_sum]
  refine ⟨rfl, ?_, trivial⟩
  funext u
  change b ^ 2 - r ^ 3 * (Real.pi * ((4 : ℤ) : ℝ) / ((3 : ℤ) : ℝ)) *
    (∑ i : Coord [k], height i ^ 2) + ε = _
  simp [sumVector, scalar]

private theorem Checks.cost {H bound : ℝ} {F : Fin k → ℝ → Space → Space}
    (h : Checks H bound F) :
    0 ≤ H ∧ H ^ 3 * (Real.pi * 4 / 3) * ∑ i : Fin k, h.height (vecCoord i) ^ 2 ≤ bound ^ 2 := by
  have pass (ε : ℝ) (hε : 0 < ε) :
      0 < H + ε ∧
        0 < bound ^ 2 - H ^ 3 * (Real.pi * 4 / 3) * ∑ i : Fin k, h.height (vecCoord i) ^ 2 + ε := by
    have test := h.budget_pass ε hε
    rw [budget_eval] at test
    exact ⟨test.1 scalarCoord, test.2.1 scalarCoord⟩
  exact ⟨(nonnegative_iff_positive_slack _).2 (fun ε hε => (pass ε hε).1),
    sub_nonneg.mp ((nonnegative_iff_positive_slack _).2 (fun ε hε => (pass ε hε).2))⟩

theorem Checks.radius_nonneg {H bound : ℝ} {F : Fin k → ℝ → Space → Space}
    (h : Checks H bound F) : 0 ≤ H :=
  h.cost.1

private theorem Samples.normSq_le {H : ℝ} {height : Tensor (Vec k)} {F : Fin k → ℝ → Space → Space}
    (h : Samples H height F) (i : Fin k) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (y : Space) (hy : y ∈ Metric.closedBall (0 : Space) H) :
    ‖F i t y‖ ^ 2 ≤ height (vecCoord i) ^ 2 := by
  apply sub_nonneg.mp
  apply (nonnegative_iff_positive_slack _).2
  intro ε hε
  simpa only [sampleAt_eval] using h i t ht y hy ε hε

/-- The support proof and the sample tests bound the exact actuator sum in
the paper's certificate clauses. -/
theorem actuator_norm {D : CellLayerData k C nE nM} {F : GivenShapeEntry k} {H : ℝ}
    (support : ActuatorSupportFacts D F H) (h : Checks H D.cert.actuatorBound D.cert.actuator) :
    ∑ i, periodLIntegral (fun σ y => ‖D.cert.actuator i σ y‖ ^ 2) ≤
      ENNReal.ofReal (D.cert.actuatorBound ^ 2) := by
  obtain ⟨hH, cost⟩ := h.cost
  let B := Metric.closedBall (0 : Space) H
  let V := H ^ 3 * (Real.pi * 4 / 3)
  let c := fun i : Fin k => h.height (vecCoord i) ^ 2
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have ball : volume B = ENNReal.ofReal V := by
    rw [EuclideanSpace.volume_closedBall_fin_three, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow hH]
  have each (i : Fin k) :
      periodLIntegral (fun σ y => ‖D.cert.actuator i σ y‖ ^ 2) ≤ ENNReal.ofReal (V * c i) := by
    have inside (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        (∫⁻ y, ENNReal.ofReal (‖D.cert.actuator i t y‖ ^ 2)) ≤ ENNReal.ofReal (V * c i) := by
      calc
        _ ≤ ∫⁻ y, B.indicator (fun _ => ENNReal.ofReal (c i)) y := by
          apply lintegral_mono
          intro y
          by_cases hy : y ∈ B
          · rw [Set.indicator_of_mem hy]
            exact ENNReal.ofReal_le_ofReal (h.samples.normSq_le i t ht y hy)
          · have hy' : H < ‖y‖ := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hy
            simp [actuator_zero_outside support hH i t y hy', hy]
        _ = _ := by
          rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet, ball,
            ENNReal.ofReal_mul hV, mul_comm]
    calc
      _ ≤ ∫⁻ _ in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (V * c i) :=
        setLIntegral_mono' measurableSet_Icc inside
      _ = _ := by simp [Real.volume_Icc]
  calc
    _ ≤ ∑ i, ENNReal.ofReal (V * c i) := Finset.sum_le_sum fun i _ => each i
    _ = ENNReal.ofReal (V * ∑ i, c i) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hV (sq_nonneg _))]
    _ ≤ _ := ENNReal.ofReal_le_ofReal cost

theorem boundInput_eval (t : ShiftEnclosure.Layout) (shift : TensorMap [P] [ShiftEnclosure.Data t])
    (w : Tensor P) (o : Coord []) :
    ((boundInput t shift).eval (.cons w .nil)).get .here o =
      ShiftEnclosure.packedEntry ((shift.eval (.cons w .nil)).get .here) 0
        ScalarField.actuatorBound.column := by
  rw [boundInput, TensorMap.pipeMaps_eval, one (shift.eval _)]
  let table := (shift.eval (.cons w .nil)).get .here
  exact ShiftEnclosure.readAt_eval
    (.here : Slot [ShiftEnclosure.Data t] (ShiftEnclosure.Data t))
    ScalarField.actuatorBound.column (.cons table .nil) o

private theorem budgetCheck_mem (s : ActuatorSupport.Layout P n k) (w : Tensor P)
    (height : TensorMap [P] [Vec k]) (bound : TensorMap [P] [R0]) (ε : ℝ)
    (h : (budgetCheck s height bound).Mem w (.cons (scalar ε) .nil)) :
    allPositive [[], []] ((budget k).eval (budgetArgs
      ((height.eval (.cons w .nil)).get .here) (ActuatorSupport.supportRadius s w)
      ((bound.eval (.cons w .nil)).get .here scalarCoord) ε)) := by
  unfold budgetCheck Region.Mem at h
  rw [TensorMap.pipeMaps_eval] at h
  simp only [TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval] at h
  change allPositive [[], []] ((budget k).eval
    ((height.eval (.cons w .nil)).append ((s.radius.eval (.cons w .nil)).append
      ((bound.eval (.cons w .nil)).append (.cons (scalar ε) .nil))))) at h
  rw [one (height.eval _), read_radius, one (bound.eval _)] at h
  have eq : (bound.eval (.cons w .nil)).get .here =
      scalar (((bound.eval (.cons w .nil)).get .here) scalarCoord) := by
    funext u
    exact congrArg ((bound.eval (.cons w .nil)).get .here) (funext fun j => Fin.elim0 j)
  rwa [eq] at h

/-- Interpret a packed budget using the same radius and actual actuator
fields as the support decoder. -/
def checks_of_packed (s : ActuatorSupport.Layout P n k) (w : Tensor P)
    (height : TensorMap [P] [Vec k]) (bound : TensorMap [P] [R0])
    {F : Fin k → ℝ → Space → Space}
    (pass : ∀ ε > 0, (budgetCheck s height bound).Mem w (.cons (fun _ => ε) .nil))
    (samples : Samples (ActuatorSupport.supportRadius s w) ((height.eval (.cons w .nil)).get .here) F) :
    Checks (ActuatorSupport.supportRadius s w) ((bound.eval (.cons w .nil)).get .here scalarCoord) F :=
  ⟨(height.eval (.cons w .nil)).get .here,
    fun ε hε => budgetCheck_mem s w height bound ε (pass ε hε), samples⟩

attribute [local irreducible] ProfileField.evaluate sample

/-- The zero-parameter evaluator reads the same field block as the compact
actuator decoder, so passing samples bound that decoded field. -/
theorem samples_of_packed (s : ActuatorSupport.Layout P n k) (w : Tensor P)
    (height : TensorMap [P] [Vec k]) (base : GivenShapeEntry k)
    {F : Fin k → ℝ → Space → Space}
    (actual : ∀ i, F i = shapeInfoField ((ActuatorSupport.shapeEntry s w base).actuatorParams i)
      ((ActuatorSupport.shapeEntry s w base).actuators i))
    (agree : ∀ i, ProfileField.AgreesWithPaper (s.chart i)
      ((s.members i).map ProfileField.CompactMember.rep) (((s.field i).eval (.cons w .nil)).get .here))
    (pass : ∀ i t, t ∈ Set.Icc (0 : ℝ) 1 →
      ∀ y ∈ Metric.closedBall (0 : Space) (ActuatorSupport.supportRadius s w), ∀ ε > 0,
      (sampleCheck s height i).Mem w
        (.cons (fun _ => ε) (.cons (fun _ => t) (.cons (ShiftEnclosure.vectorTensor y) .nil)))) :
    Samples (ActuatorSupport.supportRadius s w) ((height.eval (.cons w .nil)).get .here) F := by
  intro i t ht y hy ε hε
  let c := s.chart i
  let rs := (s.members i).map ProfileField.CompactMember.rep
  let v := ((s.field i).eval (.cons w .nil)).get .here
  let vals := (ProfileField.evaluate c rs).eval (.cons v
    (.cons (fun _ => 0) (.cons (scalar t) (.cons (ShiftEnclosure.vectorTensor y) .nil))))
  have field : vals.get .here = ShiftEnclosure.vectorTensor (F i t y) := by
    funext u
    have coord : vecCoord (u 0) = u := by
      funext j
      exact Fin.cases rfl (fun j => Fin.elim0 j) j
    have motion : ProfileField.movedShapeParams c rs v (fun _ => 0) = ProfileField.shapeParams c rs v := by
      simp [ProfileField.movedShapeParams, movedParams, phaseRate, ProfileField.shapeParams]
    rw [← coord, actual i]
    exact (agree i (fun _ => 0) t y (u 0)).trans
      (congrArg (fun p => shapeInfoField p (ProfileField.givenJets c rs v).model t y (u 0)) motion)
  let heightVal := ((height.eval (.cons w .nil)).get .here)
  have cap (u : Coord []) :
      (ShiftEnclosure.readAt (.here : Slot [Vec k] (Vec k)) i.val).eval
        (.cons heightVal .nil) u = heightVal (vecCoord i) := by
    rw [ShiftEnclosure.readAt_eval, ShiftEnclosure.packedEntry, Nat.zero_add, dite_eq_left i.isLt]
    rfl
  let capMap : TensorMap [Vec k] [R0] :=
    tensorMap [h] =>
      letTensor x : R0 := ShiftEnclosure.readAt h i.val;
      yieldTensors [x]
  have capEval : capMap.eval (.cons heightVal .nil) = .cons (scalar (heightVal (vecCoord i))) .nil :=
    congrArg (fun h => Tuple.cons (a := R0) h .nil) (funext cap)
  have h := pass i t ht y hy ε hε
  unfold sampleCheck Region.Mem at h
  simp only [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval] at h
  change allPositive [[]] (sample.eval
    (((ProfileField.evaluate c rs).eval ((s.field i).eval (.cons w .nil) |>.append
      (.cons (fun _ => 0) (.cons (scalar t) (.cons (ShiftEnclosure.vectorTensor y) .nil))))).append
      ((capMap.eval (height.eval (.cons w .nil))).append (.cons (scalar ε) .nil)))) at h
  rw [one ((s.field i).eval _), one (height.eval _), capEval] at h
  change allPositive [[]] (sample.eval (vals.append
    (.cons (scalar (heightVal (vecCoord i))) (.cons (scalar ε) .nil)))) at h
  rw [one vals, field] at h
  rw [one (sample.eval _)] at h
  exact h.1 scalarCoord

end

end AlpogeBuckmaster.Translation.ActuatorEnergy
