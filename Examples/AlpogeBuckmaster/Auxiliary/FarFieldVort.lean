import Certificate.FarFieldVort
import Auxiliary.DefectFields
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.FarFieldVort

open NumericalCertificates DefectFields ComplexNode
open private alt vortStep frame applyMat projectFrame applyMean waveMargin
  complexAction complexSquare meanMargin from Certificate.FarFieldVort
open private gate gate_eq sum_mul_gate sumScalar sumHessian scalarCoord scalar_reindex from Auxiliary.DefectFields
open private withVars restrictIndex withInputs withBound from NumericalCertificates.DSL
open private sumPositions from NumericalCertificates.Real

noncomputable section

private def tensorAlt (i a b : Fin 3) : ℝ :=
  ((i.val : ℝ) - a.val) * ((a.val : ℝ) - b.val) * ((b.val : ℝ) - i.val) / 2

private theorem vortStep_eval (H : Slot Γ H3) (env : Tuple Tensor Γ) (i j : Fin 3) :
    (vortStep H).eval env (pairCoord i j) =
      ∑ a : Fin 3, ∑ b : Fin 3, tensorAlt i a b * env.get H (Fin.cases b (pairCoord j a)) := by
  trans ∑ u : Coord [3,3,3],
    tensorAlt i (u 2) (u 0) * env.get H u * gate j (u 1)
  · simp only [vortStep, withVars, restrictIndex, indexEq, Expr.fromInteger,
      Step.eval, selectTensors, sumPositions]
    refine Finset.sum_congr rfl fun u _ => ?_
    change (((i.val : ℤ) : ℝ) - ((u 2).val : ℤ)) *
      ((((u 2).val : ℤ) : ℝ) - ((u 0).val : ℤ)) *
      ((((u 0).val : ℤ) : ℝ) - (i.val : ℤ)) / 2 * env.get H u * gate j (u 1) = _
    simp [tensorAlt]
  · rw [sumHessian, Finset.sum_comm]
    change (∑ m : Fin 3, ∑ b : Fin 3, ∑ a : Fin 3,
      tensorAlt i a b * env.get H (Fin.cases b (pairCoord m a)) * gate j m) = _
    simp only [← Finset.sum_mul, sum_mul_gate]
    exact Finset.sum_comm

private theorem applyMat_eval (A : Slot Γ J3) (u : Slot Γ V3) (env : Tuple Tensor Γ) (i : Fin 3) :
    (applyMat A u).eval env (vecCoord i) = ∑ j, env.get A (pairCoord i j) * env.get u (vecCoord j) := by
  trans ∑ a : Coord [3,3], ∑ x : Coord [3],
    env.get A a * env.get u x * gate i (a 0) * gate (a 1) (x 0)
  · simp only [applyMat, withVars, restrictIndex, indexEq, Expr.fromInteger,
      Step.eval, selectTensors, sumPositions]
    iterate 2
      refine Finset.sum_congr rfl fun _ _ => ?_
    rfl
  · simp_rw [sumMatrix, sumVector]
    change (∑ a : Fin 3, ∑ j : Fin 3, ∑ b : Fin 3,
      env.get A (pairCoord a j) * env.get u (vecCoord b) * gate i a * gate j b) = _
    simp only [sum_mul_gate, ← Finset.sum_mul]

private theorem projectFrame_eval (F : Slot Γ J3) (u : Slot Γ V3) (env : Tuple Tensor Γ) (b : Fin 3) :
    (projectFrame F u).eval env (vecCoord b) = ∑ i, env.get F (pairCoord i b) * env.get u (vecCoord i) := by
  trans ∑ a : Coord [3,3], ∑ x : Coord [3],
    env.get F a * env.get u x * gate b (a 1) * gate (a 0) (x 0)
  · simp only [projectFrame, withVars, restrictIndex, indexEq, Expr.fromInteger,
      Step.eval, selectTensors, sumPositions]
    iterate 2
      refine Finset.sum_congr rfl fun _ _ => ?_
    rfl
  · simp_rw [sumMatrix, sumVector]
    change (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3,
      env.get F (pairCoord i j) * env.get u (vecCoord a) * gate b j * gate i a) = _
    simp only [sum_mul_gate]

private theorem applyMean_eval (M : Slot Γ (CMat 3 3)) (u : Slot Γ V3)
    (env : Tuple Tensor Γ) (i : Fin 3) :
    (applyMean M u).eval env (vecCoord i) = ∑ j, (env.get M (pairCoord i j)).re * env.get u (vecCoord j) := by
  trans ∑ a : Coord [3,3], ∑ x : Coord [3],
    (env.get M a).re * env.get u x * gate i (a 0) * gate (a 1) (x 0)
  · simp only [applyMean, withVars, restrictIndex, indexEq, Expr.fromInteger,
      Step.eval, selectTensors, sumPositions]
    iterate 2
      refine Finset.sum_congr rfl fun _ _ => ?_
    rfl
  · simp_rw [sumMatrix, sumVector]
    change (∑ a : Fin 3, ∑ j : Fin 3, ∑ b : Fin 3,
      (env.get M (pairCoord a j)).re * env.get u (vecCoord b) * gate i a * gate j b) = _
    simp only [sum_mul_gate, ← Finset.sum_mul]

private def frameEntry (θ : ℝ) (i a : Fin 3) : ℝ :=
  gate i 0 * (gate a 0 * Real.cos θ - gate a 1 * Real.sin θ) +
    gate i 1 * (gate a 0 * Real.sin θ + gate a 1 * Real.cos θ) + gate i 2 * gate a 2

private theorem frame_eval (θ : Slot Γ R0) (env : Tuple Tensor Γ) (i a : Fin 3) :
    (frame θ).eval env (pairCoord i a) = frameEntry (env.get θ scalarCoord) i a := by
  change (∑ u : Coord [], frameEntry (env.get θ u) i a) = _
  simp_rw [scalar_reindex, sumScalar]

private theorem waveMargin_eval (n d b ε : Slot Γ R0) (env : Tuple Tensor Γ) (o : Coord []) :
    (waveMargin n d b ε).eval env o =
      env.get b scalarCoord * Real.sqrt (env.get n scalarCoord) -
        Real.sqrt (env.get d scalarCoord) + env.get ε scalarCoord := by
  change (∑ x : Coord [], ∑ y : Coord [], ∑ z : Coord [], ∑ w : Coord [],
    (env.get b z * Real.sqrt (env.get n x) - Real.sqrt (env.get d y) + env.get ε w)) = _
  simp_rw [scalar_reindex, sumScalar]

private theorem complexAction_eval (M : Slot Γ (CMat 3 3)) (u : Slot Γ (CVec 3))
    (env : Tuple Tensor Γ) (i : Fin 3) :
    (complexAction M u).eval env (vecCoord i) = ∑ j, env.get M (pairCoord i j) * env.get u (vecCoord j) := by
  trans ∑ a : Coord [3,3], ∑ x : Coord [3],
    env.get M a * env.get u x * (gate i (a 0) : ℂ) * (gate (a 1) (x 0) : ℂ)
  · simp only [complexAction, withVars, restrictIndex, indexEq, Expr.fromInteger,
      Step.eval, selectTensors, sumPositions]
    iterate 2
      refine Finset.sum_congr rfl fun _ _ => ?_
    rfl
  · simp_rw [sumMatrix, sumVector]
    change (∑ a : Fin 3, ∑ j : Fin 3, ∑ b : Fin 3,
      env.get M (pairCoord a j) * env.get u (vecCoord b) * (gate i a : ℂ) * (gate j b : ℂ)) = _
    simp [gate_eq, apply_ite, Finset.sum_ite_irrel]

private theorem complexSquare_eval (u : Slot Γ (CVec 3)) (env : Tuple Tensor Γ) (o : Coord []) :
    (complexSquare u).eval env o = ∑ i, ‖env.get u (vecCoord i)‖ ^ 2 := by
  change (∑ x : Coord [3], ((env.get u x).re^2 + (env.get u x).im^2)) = _
  rw [sumVector]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa only [Complex.normSq_apply, pow_two] using (Complex.sq_norm (env.get u (vecCoord i))).symm

private theorem meanMargin_eval (n d b ε : Slot Γ R0) (env : Tuple Tensor Γ) (o : Coord []) :
    (meanMargin n d b ε).eval env o =
      (env.get b scalarCoord)^2 * env.get n scalarCoord -
        env.get d scalarCoord + env.get ε scalarCoord := by
  change (∑ x : Coord [], ∑ y : Coord [], ∑ z : Coord [], ∑ w : Coord [],
    ((env.get b z)^2 * env.get n x - env.get d y + env.get ε w)) = _
  simp_rw [scalar_reindex, sumScalar]

def meanArguments (M : Fin 3 → Fin 3 → ℂ) (u : Fin 3 → ℂ) (b ε : ℝ) :
    Tuple Tensor [CMat 3 3, CVec 3, R0, R0] :=
  .cons (fun x => M (x 0) (x 1)) (.cons (fun x => u (x 0))
    (.cons (fun _ => b) (.cons (fun _ => ε) .nil)))

attribute [local irreducible] Step.eval in
theorem mean_eval (M : Fin 3 → Fin 3 → ℂ) (u : Fin 3 → ℂ) (b ε : ℝ) (o : Coord []) :
    (mean.eval (meanArguments M u b ε)).get .here o =
      b ^ 2 * (∑ i, ‖u i‖ ^ 2) - (∑ i, ‖∑ j, M i j * u j‖ ^ 2) + ε := by
  conv_lhs =>
    arg 1
    arg 1
    unfold mean withInputs
    whnf
    dsimp only [withBound]
  simp only [TensorMap.eval, selectTensors, Tuple.get, meanMargin_eval, complexSquare_eval,
    complexAction_eval, meanArguments]
  rfl

end
end AlpogeBuckmaster.Translation.FarFieldVort
