import Auxiliary.DefectFields

namespace AlpogeBuckmaster.Translation.DefectFields
open NumericalCertificates
open private quadraticSpatialStep quadraticResultStep from Certificate.DefectFields
open private gate gate_eq sum_mul_gate sumScalar scalarCoord scalar_reindex from Auxiliary.DefectFields
open private withInputs withBound withVars restrictIndex scalarSlot from NumericalCertificates.DSL
open private sumPositions from NumericalCertificates.Real

set_option autoImplicit false
noncomputable section

variable {Γ : List TensorTy}

private theorem quadratic_spatial_step_eval (gradI gradL : Slot Γ J3) (wi wl : Slot Γ V3)
    (env : Tuple Tensor Γ) (i : Fin 3) :
    (quadraticSpatialStep gradI gradL wi wl).eval env (vecCoord i) =
      ∑ j : Fin 3, (env.get gradL (pairCoord i j) * env.get wi (vecCoord j) -
        (env.get gradI (pairCoord j i) * env.get wl (vecCoord j) +
          env.get gradL (pairCoord j i) * env.get wi (vecCoord j)) / 2) := by
  trans ∑ a : Coord [3,3], ∑ b : Coord [3,3], ∑ c : Coord [3,3], ∑ u : Coord [3], ∑ v : Coord [3],
    (env.get gradL a * env.get wi u -
      (env.get gradI b * env.get wl v + env.get gradL c * env.get wi u) / 2) *
      gate i (a 0) * gate (a 1) (b 0) * gate i (b 1) * gate (a 1) (c 0) *
        gate i (c 1) * gate (a 1) (u 0) * gate (a 1) (v 0)
  · simp only [quadraticSpatialStep, withVars, restrictIndex, indexEq, Expr.fromInteger,
      Step.eval, selectTensors, sumPositions]
    iterate 5
      refine Finset.sum_congr rfl fun _ _ => ?_
    rfl
  · simp_rw [sumMatrix, sumVector]
    change (∑ a : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ b : Fin 3, ∑ m : Fin 3, ∑ c : Fin 3,
      ∑ u : Fin 3, ∑ v : Fin 3,
      (env.get gradL (pairCoord a j) * env.get wi (vecCoord u) -
        (env.get gradI (pairCoord l b) * env.get wl (vecCoord v) +
          env.get gradL (pairCoord m c) * env.get wi (vecCoord u)) / 2) *
        gate i a * gate j l * gate i b * gate j m * gate i c * gate j u * gate j v) = _
    simp only [sum_mul_gate]
    simp [gate_eq, mul_ite, Finset.sum_ite_irrel]

private theorem quadratic_result_step_eval (freqI : Slot Γ R0) (dtWl spatial : Slot Γ V3)
    (env : Tuple Tensor Γ) (i : Fin 3) :
    (quadraticResultStep freqI dtWl spatial).eval env (vecCoord i) =
      env.get freqI scalarCoord * env.get dtWl (vecCoord i) + env.get spatial (vecCoord i) := by
  trans ∑ z : Coord [], ∑ d : Coord [3], ∑ s : Coord [3],
    (env.get freqI z * env.get dtWl d + env.get spatial s) * gate i (d 0) * gate i (s 0)
  · simp only [quadraticResultStep, withVars, restrictIndex, scalarSlot, indexEq, Expr.fromInteger,
      Step.eval, selectTensors, sumPositions]
    iterate 3
      refine Finset.sum_congr rfl fun _ _ => ?_
    rfl
  · simp_rw [scalar_reindex (env.get freqI), sumScalar, sumVector]
    change (∑ d : Fin 3, ∑ s : Fin 3,
      (env.get freqI scalarCoord * env.get dtWl (vecCoord d) + env.get spatial (vecCoord s)) *
        gate i d * gate i s) = _
    simp only [sum_mul_gate]

attribute [local irreducible] Step.eval

/-- The first tangent supplies the frequency and the second supplies the time derivative. -/
theorem quadratic_eval (freqI : ℝ) (wi wl dtWl : Components) (gradI gradL : JacobianEntries)
    (i : Fin 3) :
    (quadratic.eval (quadraticArguments freqI wi wl dtWl gradI gradL)).get .here (vecCoord i) =
      freqI * dtWl i + ∑ j, (gradL i j * wi j - (gradI j i * wl j + gradL j i * wi j) / 2) := by
  conv_lhs =>
    arg 1
    arg 1
    unfold quadratic withInputs
    whnf
    dsimp only [withBound]
  simp only [TensorMap.eval, selectTensors, Tuple.get, quadratic_result_step_eval, quadraticArguments,
    quadratic_spatial_step_eval]
  rfl

end
end AlpogeBuckmaster.Translation.DefectFields
