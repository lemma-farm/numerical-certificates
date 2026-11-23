import Certificate.AdjointDefectCentre
import Auxiliary.ShiftPoints
import Translation.DefectFields

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode DefectFields Breakdown Breakdown.AdjointDefect
open ShiftEnclosure (vectorTensor)
open private laplacian_step_eval gate gate_eq sumScalar sumHessian
  from Auxiliary.DefectFields
open private laplacianStep from Certificate.DefectFields
open private transposeDivergence addPinDivergence pinDivergenceSum from Certificate.AdjointDefectCentre
open private sum_coord from Translation.DefectFieldsCoordinates
open private sumPositions from NumericalCertificates.Real
open private withVars restrictIndex from NumericalCertificates.DSL

noncomputable section
set_option maxHeartbeats 1000000

private abbrev scalar (r : ℝ) : Tensor R0 := fun _ => r

def hessianTensor (H : Space →L[ℝ] Space →L[ℝ] Space) : Tensor H3 :=
  fun u => H (unitVector (u 1)) (unitVector (u 2)) (u 0)

private theorem vec_tuple (T : Tuple Tensor [V3]) (v : Space)
    (h : ∀ i : Fin 3, T.get .here (vecCoord i) = v i) :
    T = .cons (vectorTensor v) .nil := by
  cases T with | cons t ts =>
  cases ts
  congr 1
  funext u
  have eta : vecCoord (u 0) = u := by
    funext i
    exact Fin.cases rfl (fun j => Fin.elim0 j) i
  rw [← eta]
  exact h (u 0)

theorem laplacian_eval (H : Space →L[ℝ] Space →L[ℝ] Space) :
    laplacian.eval (.cons (hessianTensor H) .nil) = .cons (vectorTensor (secondDerivTrace H)) .nil := by
  apply vec_tuple
  intro i
  change (laplacianStep (.here : Slot [H3] _)).eval (.cons (hessianTensor H) .nil) (vecCoord i) = _
  rw [laplacian_step_eval]
  exact (sum_coord _ _ _).symm

private theorem transposeDivergence_eval (H : Space →L[ℝ] Space →L[ℝ] Space)
    (env : Tuple Tensor Γ) (s : Slot Γ H3) (h : env.get s = hessianTensor H) (i : Fin 3) :
    (transposeDivergence s).eval env (vecCoord i) =
      ∑ j : Fin 3, H (unitVector j) (unitVector i) j := by
  trans ∑ u : Coord [3,3,3], env.get s u * gate (u 0) (u 1) * gate i (u 2)
  · simp only [transposeDivergence, withVars, restrictIndex, indexEq, Expr.fromInteger,
      Step.eval, selectTensors, sumPositions]
    apply Finset.sum_congr rfl
    intro u _
    rfl
  rw [sumHessian, h]
  change (∑ a : Fin 3, ∑ b : Fin 3, ∑ j : Fin 3,
    H (unitVector b) (unitVector j) a * gate a b * gate i j) = _
  simp [gate_eq, mul_ite]

def generatorDiv (H : Space →L[ℝ] Space →L[ℝ] Space) : Space :=
  ∑ j : Fin 3, (H (unitVector j) (unitVector j) -
    ContinuousLinearMap.adjoint (H (unitVector j)) (unitVector j))

private theorem adjoint_coord (K : Space →L[ℝ] Space) (i j : Fin 3) :
    K.adjoint (unitVector j) i = K (unitVector i) j := by
  have lhs := EuclideanSpace.inner_basisFun_real (Fin 3) (K.adjoint (unitVector j)) i
  have rhs := EuclideanSpace.inner_basisFun_real (Fin 3) (K (unitVector i)) j
  rw [EuclideanSpace.basisFun_apply] at lhs rhs
  rw [← lhs, ← rhs, K.adjoint_inner_left, real_inner_comm]
  rfl

theorem pinGeneratorDivergence_eval (H : Space →L[ℝ] Space →L[ℝ] Space) :
    pinGeneratorDivergence.eval (.cons (hessianTensor H) .nil) = .cons (vectorTensor (generatorDiv H)) .nil := by
  apply vec_tuple
  intro i
  let env : Tuple Tensor [H3] := .cons (hessianTensor H) .nil
  let a := (laplacianStep (.here : Slot [H3] _)).eval env
  let b := (transposeDivergence (.next .here : Slot [V3,H3] _)).eval (.cons a env)
  change (∑ u : Coord [3], ∑ v : Coord [3], (a u-b v)*gate i (u 0)*gate i (v 0)) = _
  simp_rw [sumVector]
  change (∑ u : Fin 3, ∑ v : Fin 3, (a (vecCoord u)-b (vecCoord v))*gate i u*gate i v) = _
  simp only [gate_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [show a (vecCoord i) = _ from laplacian_step_eval _ env i,
    show b (vecCoord i) = _ from transposeDivergence_eval H (.cons a env) (.next .here) rfl i]
  simp only [generatorDiv, sum_coord, PiLp.sub_apply, adjoint_coord, Finset.sum_sub_distrib]
  rfl

private theorem addPinDivergence_eval (d : ℝ) (g gs : Space) :
    addPinDivergence.eval (.cons (scalar d) (.cons (vectorTensor g) (.cons (vectorTensor gs) .nil))) =
      .cons (vectorTensor (d • g + gs)) .nil := by
  apply vec_tuple
  intro i
  change (∑ _ : Coord [], ∑ a : Coord [3], ∑ b : Coord [3],
    (d*g (a 0)+gs (b 0))*gate i (a 0)*gate i (b 0)) = _
  simp_rw [sumScalar, sumVector]
  change (∑ a : Fin 3, ∑ b : Fin 3, (d*g a+gs b)*gate i a*gate i b) = _
  simp [gate_eq, mul_ite, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

/-- Each pin summand uses the coefficient in the row and the actual
second derivative of its corresponding generator. -/
theorem pinDivergence_eval (coef : Fin k → TensorMap Γ [R0]) (hess : Fin k → TensorMap Γ [H3])
    (env : Tuple Tensor Γ) (d : Fin k → ℝ) (H : Fin k → Space →L[ℝ] Space →L[ℝ] Space)
    (hd : ∀ i, (coef i).eval env = .cons (scalar (d i)) .nil)
    (hH : ∀ i, (hess i).eval env = .cons (hessianTensor (H i)) .nil) :
    (pinDivergence coef hess).eval env = .cons (vectorTensor (∑ i, d i • generatorDiv (H i))) .nil := by
  have loop (js : List (Fin k)) : (pinDivergenceSum coef hess js).eval env =
      .cons (vectorTensor ((js.map fun i => d i • generatorDiv (H i)).sum)) .nil := by
    induction js with
    | nil =>
      apply vec_tuple
      intro i
      change (0 : ℝ) = _
      simp
    | cons j js ih =>
      simp only [pinDivergenceSum, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval,
        ih, hd, hH, pinGeneratorDivergence_eval, List.map_cons, List.sum_cons]
      exact addPinDivergence_eval _ _ _
  rw [pinDivergence, loop, ← List.ofFn_id, List.map_ofFn, List.sum_ofFn]
  rfl

theorem centreRemainder_eval (weight : ℝ) (t lapZ gen gp lapTheta lapPhi divFlux : Space) :
    centreRemainder.eval (.cons (scalar weight) (.cons (vectorTensor t) (.cons (vectorTensor lapZ)
      (.cons (vectorTensor gen) (.cons (vectorTensor gp) (.cons (vectorTensor lapTheta)
        (.cons (vectorTensor lapPhi) (.cons (vectorTensor divFlux) .nil)))))))) =
      .cons (vectorTensor (t-lapZ+gen+gp+lapTheta+weight • lapPhi-divFlux)) .nil := by
  apply vec_tuple
  intro i
  let base (u : Coord [3]) : ℝ :=
    ∑ a : Coord [3], ∑ b : Coord [3], ∑ c : Coord [3],
      (t (a 0)-lapZ (b 0)+gen (c 0))*gate (u 0) (a 0)*gate (u 0) (b 0)*gate (u 0) (c 0)
  let pot (u : Coord [3]) : ℝ :=
    ∑ _ : Coord [], ∑ p : Coord [3], ∑ h : Coord [3], ∑ g : Coord [3],
      (gp (p 0)+lapTheta (h 0)+weight*lapPhi (g 0))*gate (u 0) (p 0)*gate (u 0) (h 0)*gate (u 0) (g 0)
  change (∑ a : Coord [3], ∑ b : Coord [3], ∑ f : Coord [3],
    (base a+pot b-divFlux (f 0))*gate i (a 0)*gate i (b 0)*gate i (f 0)) = _
  have hbase (j : Fin 3) : base (vecCoord j) = t j-lapZ j+gen j := by
    simp only [base, sumVector]
    change (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      (t a-lapZ b+gen c)*gate j a*gate j b*gate j c) = _
    simp [gate_eq, mul_ite]
  have hp (j : Fin 3) : pot (vecCoord j) = gp j+lapTheta j+weight*lapPhi j := by
    simp only [pot, sumScalar, sumVector]
    change (∑ p : Fin 3, ∑ h : Fin 3, ∑ g : Fin 3,
      (gp p+lapTheta h+weight*lapPhi g)*gate j p*gate j h*gate j g) = _
    simp [gate_eq, mul_ite]
  simp only [sumVector]
  change (∑ a : Fin 3, ∑ b : Fin 3, ∑ f : Fin 3,
    (base (vecCoord a)+pot (vecCoord b)-divFlux f)*gate i a*gate i b*gate i f) = _
  simp only [gate_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hbase, hp,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- At a point where the adjoint and generator Jacobians are differentiable,
the divergence of the installed pin flux has the stated skew contraction. -/
theorem pinFlux_divergence (r : AdjointDefectEntry k) (σ : ℝ) (y : Space)
    (adj : DifferentiableAt ℝ (fun x => fderiv ℝ (r.field σ) x) y)
    (gens : ∀ l, DifferentiableAt ℝ (fun x => fderiv ℝ (r.pins.generator l σ) x) y) :
    matrixDivergence (r.pinFlux σ) y =
      secondDerivTrace (secondDeriv (r.field σ) y) -
        ∑ l, r.pinCoef l • generatorDiv (secondDeriv (r.pins.generator l σ) y) := by
  let Adj : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  let G (l : Fin k) := secondDeriv (r.pins.generator l σ) y
  have skew (l : Fin k) (_ : l ∈ Finset.univ) :
      HasFDerivAt (fun x => r.pinCoef l • (fderiv ℝ (r.pins.generator l σ) x -
        (fderiv ℝ (r.pins.generator l σ) x).adjoint)) (r.pinCoef l • (G l - Adj.comp (G l))) y := by
    exact ((gens l).hasFDerivAt.sub (Adj.hasFDerivAt.comp y (gens l).hasFDerivAt)).const_smul (r.pinCoef l)
  have der : HasFDerivAt (r.pinFlux σ) (secondDeriv (r.field σ) y -
      ∑ l, r.pinCoef l • (G l - Adj.comp (G l))) y :=
    adj.hasFDerivAt.sub (HasFDerivAt.fun_sum skew)
  ext i
  simp only [matrixDivergence, der.fderiv, secondDerivTrace, generatorDiv, sum_coord,
    sub_apply, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, Adj, G]
  rfl

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
