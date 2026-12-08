import Certificate.DefectFields
import NumericalCertificates.Auxiliary
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.DefectFields
open NumericalCertificates RealNode
open private centreTransportStep kineticStep laplacianStep forceStep centreResultStep
  linearTransportStep linearKineticStep linearResultStep quadraticSpatialStep quadraticResultStep
  from Certificate.DefectFields
open private sumPositions from NumericalCertificates.Real
open private withInputs withBound withVars restrictIndex scalarSlot from NumericalCertificates.DSL

set_option autoImplicit false
noncomputable section

variable {k n : ℕ} {Γ : List TensorTy}

abbrev Components := Fin 3 → ℝ
abbrev JacobianEntries := Fin 3 → Fin 3 → ℝ
abbrev HessianEntries := Fin 3 → Fin 3 → Fin 3 → ℝ

def centreArguments (freq : ℝ) (lam : Fin k → ℝ) (act : Fin k → Components)
    (y w dtW : Components) (grad : JacobianEntries) (hess : HessianEntries)
    (gradPressure : Components) : Tuple Tensor [R0,Vec k,Mat k 3,V3,V3,V3,J3,H3,V3] :=
  .cons (fun _ => freq) (.cons (fun u => lam (u 0)) (.cons (fun u => act (u 0) (u 1))
    (.cons (fun u => y (u 0)) (.cons (fun u => w (u 0)) (.cons (fun u => dtW (u 0))
      (.cons (fun u => grad (u 0) (u 1)) (.cons (fun u => hess (u 0) (u 1) (u 2))
        (.cons (fun u => gradPressure (u 0)) .nil))))))))

def linearArguments (freq freqI : ℝ) (lam : Fin k → ℝ) (act : Fin k → Components)
    (y w wi dtW dtWi : Components) (grad gradI : JacobianEntries) (hessI : HessianEntries)
    (gradPressure : Components) : Tuple Tensor [R0,R0,Vec k,Mat k 3,V3,V3,V3,V3,V3,J3,J3,H3,V3] :=
  .cons (fun _ => freq) (.cons (fun _ => freqI) (.cons (fun u => lam (u 0))
    (.cons (fun u => act (u 0) (u 1)) (.cons (fun u => y (u 0)) (.cons (fun u => w (u 0))
      (.cons (fun u => wi (u 0)) (.cons (fun u => dtW (u 0)) (.cons (fun u => dtWi (u 0))
        (.cons (fun u => grad (u 0) (u 1)) (.cons (fun u => gradI (u 0) (u 1))
          (.cons (fun u => hessI (u 0) (u 1) (u 2)) (.cons (fun u => gradPressure (u 0)) .nil))))))))))))

def quadraticArguments (freqI : ℝ) (wi wl dtWl : Components) (gradI gradL : JacobianEntries) :
    Tuple Tensor [R0,V3,V3,V3,J3,J3] :=
  .cons (fun _ => freqI) (.cons (fun u => wi (u 0)) (.cons (fun u => wl (u 0))
    (.cons (fun u => dtWl (u 0)) (.cons (fun u => gradI (u 0) (u 1))
      (.cons (fun u => gradL (u 0) (u 1)) .nil)))))

private def gate (i j : Fin n) : ℝ := ((if (i.val : ℤ) - j.val = 0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_eq (i j : Fin n) : gate i j = if i = j then 1 else 0 := by
  simp [gate, sub_eq_zero, Fin.ext_iff.symm, apply_ite]

private theorem sum_mul_gate (i : Fin n) (f : Fin n → ℝ) :
    (∑ j, f j * gate i j) = f i := by
  simp [gate_eq, mul_ite]

private theorem sumScalar {M : Type*} [AddCommMonoid M] (c : M) : (∑ _ : Coord [], c) = c := by
  simp [Coord]

private theorem sumHessian (f : Coord [3,3,3] → ℝ) :
    ∑ u, f u = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, f (Fin.cases a (pairCoord b c)) := by
  let e : Fin 3 × Coord [3,3] ≃ Coord [3,3,3] :=
    { toFun := fun ⟨a, u⟩ => Fin.cases a u
      invFun := fun u => ⟨u 0, fun j => u j.succ⟩
      left_inv := fun _ => rfl
      right_inv := fun u => by funext i; exact Fin.cases rfl (fun _ => rfl) i }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp_rw [sumMatrix]
  rfl

private theorem transport_step_eval (g : Slot Γ J3) (y w : Slot Γ V3) (env : Tuple Tensor Γ)
    (i : Fin 3) :
    (centreTransportStep g y w).eval env (vecCoord i) =
      ∑ j, env.get g (pairCoord i j) * (env.get y (vecCoord j) / 2 + env.get w (vecCoord j)) := by
  trans ∑ a : Coord [3,3], ∑ u : Coord [3], ∑ v : Coord [3],
    env.get g a * (env.get y u / 2 + env.get w v) *
      gate i (a 0) * gate (a 1) (u 0) * gate (a 1) (v 0)
  · simp only [centreTransportStep, withVars, restrictIndex, indexEq, Expr.fromInteger,
      Step.eval, selectTensors, sumPositions]
    iterate 3
      refine Finset.sum_congr rfl fun _ _ => ?_
    rfl
  · simp_rw [sumMatrix, sumVector]
    change (∑ a : Fin 3, ∑ j : Fin 3, ∑ u : Fin 3, ∑ v : Fin 3,
      env.get g (pairCoord a j) * (env.get y (vecCoord u) / 2 + env.get w (vecCoord v)) *
        gate i a * gate j u * gate j v) = _
    simp only [sum_mul_gate]
    simp [gate_eq, mul_ite, Finset.sum_ite_irrel]

private theorem kinetic_step_eval (g : Slot Γ J3) (w : Slot Γ V3) (env : Tuple Tensor Γ)
    (i : Fin 3) :
    (kineticStep g w).eval env (vecCoord i) =
      ∑ j, env.get g (pairCoord j i) * env.get w (vecCoord j) := by
  trans ∑ a : Coord [3,3], ∑ v : Coord [3],
    env.get g a * env.get w v * gate i (a 1) * gate (a 0) (v 0)
  · simp only [kineticStep, withVars, restrictIndex, indexEq, Expr.fromInteger,
      Step.eval, selectTensors, sumPositions]
    iterate 2
      refine Finset.sum_congr rfl fun _ _ => ?_
    rfl
  · simp_rw [sumMatrix, sumVector]
    change (∑ a : Fin 3, ∑ b : Fin 3, ∑ v : Fin 3,
      env.get g (pairCoord a b) * env.get w (vecCoord v) * gate i b * gate a v) = _
    simp only [sum_mul_gate]

private theorem laplacian_step_eval (h : Slot Γ H3) (env : Tuple Tensor Γ) (i : Fin 3) :
    (laplacianStep h).eval env (vecCoord i) =
      ∑ j : Fin 3, env.get h (Fin.cases i (pairCoord j j)) := by
  trans ∑ a : Coord [3,3,3], env.get h a * gate i (a 0) * gate (a 1) (a 2)
  · simp only [laplacianStep, withVars, restrictIndex, indexEq, Expr.fromInteger,
      Step.eval, selectTensors, sumPositions]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rfl
  · rw [sumHessian]
    change (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      env.get h (Fin.cases a (pairCoord b c)) * gate i a * gate b c) = _
    simp only [sum_mul_gate]
    simp [gate_eq, mul_ite, Finset.sum_ite_irrel]

private theorem force_step_eval (lam : Slot Γ (Vec k)) (act : Slot Γ (Mat k 3))
    (env : Tuple Tensor Γ) (i : Fin 3) :
    (forceStep lam act).eval env (vecCoord i) =
      ∑ j : Fin k, env.get lam (vecCoord j) * env.get act (pairCoord j i) := by
  trans ∑ u : Coord [k], ∑ a : Coord [k,3],
    env.get lam u * env.get act a * gate (u 0) (a 0) * gate i (a 1)
  · simp only [forceStep, withVars, restrictIndex, indexEq, Expr.fromInteger,
      Step.eval, selectTensors, sumPositions]
    iterate 2
      refine Finset.sum_congr rfl fun _ _ => ?_
    rfl
  · simp_rw [sumVector, sumMatrix]
    change (∑ j : Fin k, ∑ a : Fin k, ∑ b : Fin 3,
      env.get lam (vecCoord j) * env.get act (pairCoord a b) * gate j a * gate i b) = _
    simp only [sum_mul_gate]

private def scalarCoord : Coord [] := fun i => Fin.elim0 i

private theorem scalar_reindex (s : Tensor R0) (u : Coord []) : s u = s scalarCoord :=
  congrArg s (funext fun i => Fin.elim0 i)

private theorem centre_result_step_eval (freq : Slot Γ R0)
    (dtW w tr lap f p kin : Slot Γ V3) (env : Tuple Tensor Γ) (i : Fin 3) :
    (centreResultStep freq dtW w tr lap f p kin).eval env (vecCoord i) =
      env.get freq scalarCoord * env.get dtW (vecCoord i) + env.get w (vecCoord i) / 2 +
        env.get tr (vecCoord i) - env.get lap (vecCoord i) + env.get f (vecCoord i) +
        env.get p (vecCoord i) - env.get kin (vecCoord i) := by
  trans ∑ s : Coord [], ∑ d : Coord [3], ∑ v : Coord [3], ∑ a : Coord [3], ∑ h : Coord [3],
    ∑ t : Coord [3], ∑ q : Coord [3], ∑ b : Coord [3],
    (env.get freq s * env.get dtW d + env.get w v / 2 + env.get tr a - env.get lap h +
      env.get f t + env.get p q - env.get kin b) *
      gate i (d 0) * gate i (v 0) * gate i (a 0) * gate i (h 0) *
        gate i (t 0) * gate i (q 0) * gate i (b 0)
  · simp only [centreResultStep, withVars, restrictIndex, scalarSlot, indexEq, Expr.fromInteger,
      Step.eval, selectTensors, sumPositions]
    iterate 8
      refine Finset.sum_congr rfl fun _ _ => ?_
    rfl
  · simp_rw [scalar_reindex, sumScalar, sumVector]
    change (∑ d : Fin 3, ∑ v : Fin 3, ∑ a : Fin 3, ∑ h : Fin 3, ∑ t : Fin 3,
      ∑ q : Fin 3, ∑ b : Fin 3,
      (env.get freq scalarCoord * env.get dtW (vecCoord d) + env.get w (vecCoord v) / 2 +
        env.get tr (vecCoord a) - env.get lap (vecCoord h) + env.get f (vecCoord t) +
        env.get p (vecCoord q) - env.get kin (vecCoord b)) *
        gate i d * gate i v * gate i a * gate i h * gate i t * gate i q * gate i b) = _
    simp only [sum_mul_gate]

attribute [local irreducible] Step.eval in
theorem centre_eval (freq : ℝ) (lam : Fin k → ℝ) (act : Fin k → Components)
    (y w dtW : Components) (grad : JacobianEntries) (hess : HessianEntries)
    (p : Components) (i : Fin 3) :
    ((centre k).eval (centreArguments freq lam act y w dtW grad hess p)).get .here (vecCoord i) =
      freq * dtW i + w i / 2 + (∑ j, grad i j * (y j / 2 + w j)) - (∑ j, hess i j j) +
        (∑ j, lam j * act j i) + p i - (∑ j, grad j i * w j) := by
  conv_lhs =>
    arg 1
    arg 1
    unfold centre withInputs
    whnf
    dsimp only [withBound]
  simp only [TensorMap.eval, selectTensors, Tuple.get, centre_result_step_eval, centreArguments,
    transport_step_eval, laplacian_step_eval, force_step_eval, kinetic_step_eval]
  rfl

private theorem linear_transport_step_eval (g gI : Slot Γ J3) (wi w y : Slot Γ V3)
    (env : Tuple Tensor Γ) (i : Fin 3) :
    (linearTransportStep g gI wi w y).eval env (vecCoord i) =
      ∑ j, (env.get g (pairCoord i j) * env.get wi (vecCoord j) +
        env.get gI (pairCoord i j) * (env.get w (vecCoord j) + env.get y (vecCoord j) / 2)) := by
  trans ∑ a : Coord [3,3], ∑ b : Coord [3,3], ∑ u : Coord [3], ∑ v : Coord [3], ∑ z : Coord [3],
    (env.get g a * env.get wi u + env.get gI b * (env.get w v + env.get y z / 2)) *
      gate i (a 0) * gate i (b 0) * gate (a 1) (b 1) * gate (a 1) (u 0) *
        gate (a 1) (v 0) * gate (a 1) (z 0)
  · simp only [linearTransportStep, withVars, restrictIndex, indexEq, Expr.fromInteger,
      Step.eval, selectTensors, sumPositions]
    iterate 5
      refine Finset.sum_congr rfl fun _ _ => ?_
    rfl
  · simp_rw [sumMatrix, sumVector]
    change (∑ a : Fin 3, ∑ j : Fin 3, ∑ b : Fin 3, ∑ l : Fin 3,
      ∑ u : Fin 3, ∑ v : Fin 3, ∑ z : Fin 3,
      (env.get g (pairCoord a j) * env.get wi (vecCoord u) +
        env.get gI (pairCoord b l) * (env.get w (vecCoord v) + env.get y (vecCoord z) / 2)) *
        gate i a * gate i b * gate j l * gate j u * gate j v * gate j z) = _
    simp only [sum_mul_gate]
    simp [gate_eq, mul_ite, Finset.sum_ite_irrel]

private theorem linear_kinetic_step_eval (g gI : Slot Γ J3) (wi w : Slot Γ V3)
    (env : Tuple Tensor Γ) (i : Fin 3) :
    (linearKineticStep g gI wi w).eval env (vecCoord i) =
      ∑ j, (env.get g (pairCoord j i) * env.get wi (vecCoord j) +
        env.get gI (pairCoord j i) * env.get w (vecCoord j)) := by
  trans ∑ a : Coord [3,3], ∑ b : Coord [3,3], ∑ u : Coord [3], ∑ v : Coord [3],
    (env.get g a * env.get wi u + env.get gI b * env.get w v) *
      gate i (a 1) * gate (a 0) (b 0) * gate i (b 1) * gate (a 0) (u 0) * gate (a 0) (v 0)
  · simp only [linearKineticStep, withVars, restrictIndex, indexEq, Expr.fromInteger,
      Step.eval, selectTensors, sumPositions]
    iterate 4
      refine Finset.sum_congr rfl fun _ _ => ?_
    rfl
  · simp_rw [sumMatrix, sumVector]
    change (∑ j : Fin 3, ∑ a : Fin 3, ∑ l : Fin 3, ∑ b : Fin 3, ∑ u : Fin 3, ∑ v : Fin 3,
      (env.get g (pairCoord j a) * env.get wi (vecCoord u) +
        env.get gI (pairCoord l b) * env.get w (vecCoord v)) *
        gate i a * gate j l * gate i b * gate j u * gate j v) = _
    simp only [sum_mul_gate]

private theorem linear_result_step_eval (freq freqI : Slot Γ R0)
    (dtWi dtW wi tr lap f p kin : Slot Γ V3) (env : Tuple Tensor Γ) (i : Fin 3) :
    (linearResultStep freq freqI dtWi dtW wi tr lap f p kin).eval env (vecCoord i) =
      env.get freq scalarCoord * env.get dtWi (vecCoord i) +
        env.get freqI scalarCoord * env.get dtW (vecCoord i) + env.get wi (vecCoord i) / 2 +
        env.get tr (vecCoord i) - env.get lap (vecCoord i) + env.get f (vecCoord i) +
        env.get p (vecCoord i) - env.get kin (vecCoord i) := by
  trans ∑ s : Coord [], ∑ t : Coord [], ∑ d : Coord [3], ∑ e : Coord [3], ∑ v : Coord [3],
    ∑ a : Coord [3], ∑ h : Coord [3], ∑ z : Coord [3], ∑ q : Coord [3], ∑ b : Coord [3],
    (env.get freq s * env.get dtWi d + env.get freqI t * env.get dtW e + env.get wi v / 2 +
      env.get tr a - env.get lap h + env.get f z + env.get p q - env.get kin b) *
      gate i (d 0) * gate i (e 0) * gate i (v 0) * gate i (a 0) * gate i (h 0) *
        gate i (z 0) * gate i (q 0) * gate i (b 0)
  · simp (config := { maxSteps := 500000 }) only [linearResultStep, withVars, restrictIndex, scalarSlot, indexEq, Expr.fromInteger,
      Step.eval, selectTensors, sumPositions]
    iterate 10
      refine Finset.sum_congr rfl fun _ _ => ?_
    rfl
  · simp_rw [scalar_reindex, sumScalar, sumVector]
    change (∑ d : Fin 3, ∑ e : Fin 3, ∑ v : Fin 3, ∑ a : Fin 3, ∑ h : Fin 3,
      ∑ z : Fin 3, ∑ q : Fin 3, ∑ b : Fin 3,
      (env.get freq scalarCoord * env.get dtWi (vecCoord d) +
        env.get freqI scalarCoord * env.get dtW (vecCoord e) + env.get wi (vecCoord v) / 2 +
        env.get tr (vecCoord a) - env.get lap (vecCoord h) + env.get f (vecCoord z) +
        env.get p (vecCoord q) - env.get kin (vecCoord b)) *
        gate i d * gate i e * gate i v * gate i a * gate i h * gate i z * gate i q * gate i b) = _
    simp only [sum_mul_gate]

attribute [local irreducible] Step.eval in
theorem linear_eval (freq freqI : ℝ) (lam : Fin k → ℝ) (act : Fin k → Components)
    (y w wi dtW dtWi : Components) (grad gradI : JacobianEntries) (hessI : HessianEntries)
    (p : Components) (i : Fin 3) :
    ((linear k).eval (linearArguments freq freqI lam act y w wi dtW dtWi grad gradI hessI p)).get
      .here (vecCoord i) =
      freq * dtWi i + freqI * dtW i + wi i / 2 +
        (∑ j, (grad i j * wi j + gradI i j * (w j + y j / 2))) - (∑ j, hessI i j j) +
        (∑ j, lam j * act j i) + p i - (∑ j, (grad j i * wi j + gradI j i * w j)) := by
  conv_lhs =>
    arg 1
    arg 1
    unfold linear withInputs
    whnf
    dsimp only [withBound]
  simp only [TensorMap.eval, selectTensors, Tuple.get, linear_result_step_eval, linearArguments,
    linear_transport_step_eval, laplacian_step_eval, force_step_eval, linear_kinetic_step_eval]
  rfl

end
end AlpogeBuckmaster.Translation.DefectFields
