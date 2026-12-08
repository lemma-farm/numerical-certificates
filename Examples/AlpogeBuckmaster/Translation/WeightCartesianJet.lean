import Certificate.WeightCartesianJet
import Translation.WeightCartesianChartBasis
import Auxiliary.Displacement
import Auxiliary.ComplexCoordinates
import Translation.WeightDerivativeCell

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode Breakdown Breakdown.CertCell.GivenShape
open PressureShape ProfileKey
open private chartGeometry weightGeometryInputs weightPartials weightChain weightGradientPart
  weightOuter weightTT weightXX weightTX weightLinear addWeightMatrix addWeightParts
  WeightChainInputs from Certificate.WeightCartesianJet
open private eval_add eval_sub eval_mul eval_div eval_pow eval_two from Translation.CartesianChartHess
open private sumPositions lookup from NumericalCertificates.Real
open private withInputs inputRefs liftRefs withBound withVars scalarSlot restrictIndex from NumericalCertificates.DSL

noncomputable section

private theorem sum_scalar (a : ℝ) : (∑ _ : Coord [], a) = a := by simp [Coord]

private theorem delta_fin (i j : Fin 3) :
    ((if (i.val : ℤ)-j.val=0 then 1 else 0 : ℤ) : ℝ) = if i = j then 1 else 0 :=
  ComplexNode.CoordinateEvaluation.gate_cast i j

private theorem delta_two (i : Fin 3) :
    ((if (i.val : ℤ)-2=0 then 1 else 0 : ℤ) : ℝ) = if i = 2 then 1 else 0 :=
  delta_fin i (2 : Fin 3)

private theorem vector_zero (i : Fin 3) (h : 0 < [3].length) :
    vecCoord i ⟨0,h⟩ = i := rfl

private theorem vector_num (i : Fin 3) : vecCoord i 0 = i := rfl
private theorem matrix_num_zero (i j : Fin 3) : pairCoord i j 0 = i := rfl
private theorem matrix_num_one (i j : Fin 3) : pairCoord i j 1 = j := rfl

private theorem matrix_zero (i j : Fin 3) (h : 0 < [3,3].length) :
    pairCoord i j ⟨0,h⟩ = i := rfl
private theorem matrix_one (i j : Fin 3) (h : 1 < [3,3].length) :
    pairCoord i j ⟨1,h⟩ = j := rfl

private theorem eval_int_sub {V : Kind → Type} (e : ∀ {k}, V k → Scalar k)
    (a b : Expr V .int) : (a-b).eval e = a.eval e-b.eval e := rfl

private theorem eval_int_two {V : Kind → Type} (e : ∀ {k}, V k → Scalar k) :
    (2 : Expr V .int).eval e = 2 := rfl

private theorem eval_real_neg {V : Kind → Type} (e : ∀ {k}, V k → Scalar k)
    (a : Expr V .real) : (-a).eval e = -a.eval e := rfl

local macro "expand_weight_cartesian" : tactic =>
  `(tactic| simp only [withInputs, inputRefs, liftRefs, withBound, withVars, scalarSlot,
    TensorMap.eval, Step.eval, selectTensors, Tuple.get, sumPositions, lookup, Expr.eval,
    restrictIndex, indexEq, Expr.fromInteger, eval_add, eval_sub, eval_mul, eval_div, WeightChainInputs,
    eval_pow, eval_two, eval_int_sub, eval_int_two, eval_real_neg, Int.cast_natCast, Nat.cast_ofNat, sum_scalar])

private theorem select_sum (k : Fin 3) (f : Fin 3 → ℝ)
    (d : ∀ i, Decidable (k = i)) :
    (∑ i : Fin 3, @ite ℝ (k = i) (d i) (f i) 0) = f k := by
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    exact ite_eq_right hi.symm
  · simp

private theorem select_sum_rev (k : Fin 3) (f : Fin 3 → ℝ)
    (d : ∀ i, Decidable (i = k)) :
    (∑ i : Fin 3, @ite ℝ (i = k) (d i) (f i) 0) = f k := by
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    exact ite_eq_right hi
  · simp

local macro "contract_cartesian" : tactic =>
  `(tactic| simp only [sumVector, sumMatrix, vector_zero, vector_num, matrix_zero, matrix_one,
    matrix_num_zero, matrix_num_one, delta_fin, delta_two,
    mul_ite, ite_mul, mul_zero, zero_mul, mul_one, one_mul, select_sum, select_sum_rev, Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, sum_scalar])

private theorem vector_coord (i : Coord [3]) : vecCoord (i 0) = i := by
  funext a
  exact Fin.cases rfl (fun b => Fin.elim0 b) a

private theorem matrix_coord (ij : Coord [3,3]) : pairCoord (ij 0) (ij 1) = ij := by
  funext a
  refine Fin.cases rfl (fun b => Fin.cases rfl (fun c => Fin.elim0 c) b) a

private theorem chartGeometry_eval (P : ShapeParams) (y : Space) :
    chartGeometry.eval (.cons (ShiftEnclosure.vectorTensor y)
      (.cons (fun _ => ‖y‖) (.cons (fun _ => P.chartLength) .nil))) =
      .cons (fun i => radialChartDirectional P y (unitVector (i 0)))
        (.cons (fun i => heightChartDirectional y (unitVector (i 0)))
          (.cons (fun i => radialChartMixed P y (unitVector (i 0)) (unitVector (i 1)))
            (.cons (fun i => heightChartMixed y (unitVector (i 0)) (unitVector (i 1))) .nil))) := by
  let env : Tuple Tensor [Vec 3,R0,R0] :=
    .cons (ShiftEnclosure.vectorTensor y) (.cons (fun _ => ‖y‖) (.cons (fun _ => P.chartLength) .nil))
  have dt : cartesianRadialChart.eval env =
      .cons (fun i => radialChartDirectional P y (unitVector (i 0))) .nil := by
    exact congrArg (fun v : Tuple Tensor [Vec 3,Vec 3,Vec 3,Vec 3] =>
      Tuple.cons (v.get (.next .here)) (.nil : Tuple Tensor [])) (cartesianChartJet_eval P y)
  have dx : cartesianHeightChart.eval env =
      .cons (fun i => heightChartDirectional y (unitVector (i 0))) .nil := by
    exact congrArg (fun v : Tuple Tensor [Vec 3,Vec 3,Vec 3,Vec 3] =>
      Tuple.cons (v.get (.next (.next .here))) (.nil : Tuple Tensor [])) (cartesianChartJet_eval P y)
  change chartGeometry.eval env = _
  unfold chartGeometry
  simp only [TensorMap.pairMaps_eval, dt, dx]
  have second : chartSecondBasis.eval env = _ := chartSecondBasis_eval P y
  rw [second]
  rfl

def weightCartesianInputs (f ft fx ftt ftx fxx : ℝ) (y : Space) (L : ℝ) :
    Tuple Tensor WeightCartesianInputs :=
  .cons (fun _ => f) (.cons (fun _ => ft) (.cons (fun _ => fx) (.cons (fun _ => ftt)
    (.cons (fun _ => ftx) (.cons (fun _ => fxx)
      (.cons (ShiftEnclosure.vectorTensor y) (.cons (fun _ => L) .nil)))))))

private theorem weightGeometryInputs_eval (f ft fx ftt ftx fxx : ℝ) (y : Space) (L : ℝ) :
    weightGeometryInputs.eval (weightCartesianInputs f ft fx ftt ftx fxx y L) =
      .cons (ShiftEnclosure.vectorTensor y) (.cons (fun _ => ‖y‖) (.cons (fun _ => L) .nil)) := by
  let env := weightCartesianInputs f ft fx ftt ftx fxx y L
  let target : Slot WeightCartesianInputs (Vec 3) := .next (.next (.next (.next (.next (.next .here)))))
  have sq (o : Coord []) : (ShiftEnclosure.normSq target).eval env o = ‖y‖^2 :=
    ShiftEnclosure.normSq_eval target env y (fun _ => rfl) o
  let r : Tensor R0 := fun _ => ∑ a : Coord [], Real.sqrt ((ShiftEnclosure.normSq target).eval env a)
  change Tuple.cons (F := Tensor) (a := Vec 3) (ShiftEnclosure.vectorTensor y)
    (.cons r (.cons (a := R0) (fun _ => L) .nil)) = _
  have h : r = fun _ => ‖y‖ := by
    funext o
    simp only [r, sq, sum_scalar, Real.sqrt_sq (norm_nonneg y)]
  rw [h]

def chartSign (upper : Bool) (x : ℝ) : ℝ := if upper then x else -x

private theorem vector_coord_at (i : Coord [3]) (h : 0 < [3].length) :
    vecCoord (i ⟨0,h⟩) = i := vector_coord i

private theorem matrix_coord_at (ij : Coord [3,3]) (h₀ : 0 < [3,3].length) (h₁ : 1 < [3,3].length) :
    pairCoord (ij ⟨0,h₀⟩) (ij ⟨1,h₁⟩) = ij := matrix_coord ij

local macro "finish_weight_chain" : tactic =>
  `(tactic| simp only [eval_real_neg, Expr.eval, lookup, Tuple.get,
    Fintype.sum_ite_eq, Fintype.sum_ite_eq', select_sum, select_sum_rev,
    sum_scalar, vector_coord_at, matrix_coord_at])

private def chainArgs (f ft fx ftt ftx fxx : ℝ) (dt dx : Tensor (Vec 3))
    (ddt ddx : Tensor (Mat 3 3)) : Tuple Tensor WeightChainInputs :=
  .cons (fun _ => f) (.cons (fun _ => ft) (.cons (fun _ => fx)
    (.cons (fun _ => ftt) (.cons (fun _ => ftx) (.cons (fun _ => fxx)
      (.cons dt (.cons dx (.cons ddt (.cons ddx .nil)))))))))

private theorem weightGradientPart_eval (upper : Bool) (f ft fx ftt ftx fxx : ℝ)
    (dt dx : Tensor (Vec 3)) (ddt ddx : Tensor (Mat 3 3)) :
    (weightGradientPart upper).eval (chainArgs f ft fx ftt ftx fxx dt dx ddt ddx) =
      .cons (fun _ => f) (.cons (fun i => ft*dt i+fx*chartSign upper (dx i)) .nil) := by
  cases upper <;> unfold weightGradientPart chainArgs
  all_goals
    expand_weight_cartesian
    contract_cartesian
    simp only [chartSign, Bool.false_eq_true, ite_false, ite_true]
    finish_weight_chain <;> rfl

private theorem weightOuter_eval (f : ℝ) (v : Tensor (Vec 3)) :
    weightOuter.eval (.cons (fun _ => f) (.cons v .nil)) =
      .cons (fun a => f*v (vecCoord (a 1))*v (vecCoord (a 0))) .nil := by
  unfold weightOuter
  expand_weight_cartesian
  contract_cartesian
  change Tuple.cons (F := Tensor) (a := Mat 3 3) (fun o =>
    ∑ i : Fin 3, ∑ j : Fin 3, if o 0 = j then
      if o 1 = i then f * v (vecCoord i) * v (vecCoord j) else 0 else 0) .nil = _
  simp only [Fintype.sum_ite_eq, Fintype.sum_ite_eq', select_sum]

private theorem weightTX_eval (upper : Bool) (f ft fx ftt ftx fxx : ℝ)
    (dt dx : Tensor (Vec 3)) (ddt ddx : Tensor (Mat 3 3)) :
    (weightTX upper).eval (chainArgs f ft fx ftt ftx fxx dt dx ddt ddx) =
      .cons (fun a => ftx*(dt (vecCoord (a 1))*chartSign upper (dx (vecCoord (a 0)))+
        chartSign upper (dx (vecCoord (a 1)))*dt (vecCoord (a 0)))) .nil := by
  cases upper <;> unfold weightTX chainArgs
  all_goals
    expand_weight_cartesian
    contract_cartesian
    simp only [chartSign, Bool.false_eq_true, ite_false, ite_true]
    finish_weight_chain <;> rfl

private theorem weightLinear_eval (upper : Bool) (f ft fx ftt ftx fxx : ℝ)
    (dt dx : Tensor (Vec 3)) (ddt ddx : Tensor (Mat 3 3)) :
    (weightLinear upper).eval (chainArgs f ft fx ftt ftx fxx dt dx ddt ddx) =
      .cons (fun a => ft*ddt a+fx*chartSign upper (ddx a)) .nil := by
  cases upper <;> unfold weightLinear chainArgs
  all_goals
    expand_weight_cartesian
    contract_cartesian
    simp only [chartSign, Bool.false_eq_true, ite_false, ite_true]
    finish_weight_chain <;> rfl

private theorem addWeightMatrix_eval (a b : Tensor (Mat 3 3)) :
    addWeightMatrix.eval (.cons a (.cons b .nil)) = .cons (fun j => a j+b j) .nil := by
  unfold addWeightMatrix
  expand_weight_cartesian
  contract_cartesian
  change Tuple.cons (F := Tensor) (a := Mat 3 3) (fun o =>
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      if o 1 = l then if o 0 = k then if o 1 = j then if o 0 = i then
        a (pairCoord i j) + b (pairCoord k l) else 0 else 0 else 0 else 0) .nil = _
  simp only [Fintype.sum_ite_eq, Fintype.sum_ite_eq', select_sum, matrix_coord]

private theorem weightChain_eval (upper : Bool) (f ft fx ftt ftx fxx : ℝ)
    (dt dx : Tensor (Vec 3)) (ddt ddx : Tensor (Mat 3 3)) :
    (weightChain upper).eval (chainArgs f ft fx ftt ftx fxx dt dx ddt ddx) =
      .cons (fun _ => f) (.cons (fun i => ft*dt i+fx*chartSign upper (dx i))
        (.cons (fun ij =>
          let i := vecCoord (ij 0)
          let j := vecCoord (ij 1)
          ftt*dt j*dt i+ftx*(dt j*chartSign upper (dx i)+chartSign upper (dx j)*dt i)+
          fxx*chartSign upper (dx j)*chartSign upper (dx i)+ft*ddt ij+fx*chartSign upper (ddx ij)) .nil)) := by
  let env := chainArgs f ft fx ftt ftx fxx dt dx ddt ddx
  have tt : weightTT.eval env =
      .cons (fun a => ftt*dt (vecCoord (a 1))*dt (vecCoord (a 0))) .nil := by
    unfold weightTT
    rw [TensorMap.pipeMaps_eval]
    exact weightOuter_eval ftt dt
  have xx : weightXX.eval env =
      .cons (fun a => fxx*dx (vecCoord (a 1))*dx (vecCoord (a 0))) .nil := by
    unfold weightXX
    rw [TensorMap.pipeMaps_eval]
    exact weightOuter_eval fxx dx
  change (weightChain upper).eval env = _
  have hg := weightGradientPart_eval upper f ft fx ftt ftx fxx dt dx ddt ddx
  have hx := weightTX_eval upper f ft fx ftt ftx fxx dt dx ddt ddx
  have hl := weightLinear_eval upper f ft fx ftt ftx fxx dt dx ddt ddx
  change (weightGradientPart upper).eval env = _ at hg
  change (weightTX upper).eval env = _ at hx
  change (weightLinear upper).eval env = _ at hl
  simp only [weightChain, addWeightParts, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval, hg,
    tt, xx, hx, hl, Tuple.append, addWeightMatrix_eval]
  apply congrArg (fun h : Tensor (Mat 3 3) =>
    Tuple.cons (F := Tensor) (a := R0) (fun _ => f)
      (.cons (a := Vec 3) (fun i => ft*dt i+fx*chartSign upper (dx i)) (.cons h .nil)))
  funext a
  cases upper <;> simp only [chartSign, Bool.false_eq_true, ite_false, ite_true] <;> ring

/-- Evaluate the Cartesian chain rule in every pair of coordinate directions. -/
theorem weightCartesianJet_eval (upper : Bool) (P : ShapeParams)
    (f ft fx ftt ftx fxx : ℝ) (y : Space) :
    (weightCartesianJet upper).eval (weightCartesianInputs f ft fx ftt ftx fxx y P.chartLength) =
      .cons (fun _ => f)
        (.cons (fun i =>
          ft*radialChartDirectional P y (unitVector (i 0))+
            fx*chartSign upper (heightChartDirectional y (unitVector (i 0))))
          (.cons (fun ij =>
            let u := unitVector (ij 1)
            let v := unitVector (ij 0)
            let tu := radialChartDirectional P y u
            let tv := radialChartDirectional P y v
            let xu := chartSign upper (heightChartDirectional y u)
            let xv := chartSign upper (heightChartDirectional y v)
            ftt*tu*tv+ftx*(tu*xv+xu*tv)+fxx*xu*xv+
              ft*radialChartMixed P y v u+fx*chartSign upper (heightChartMixed y v u)) .nil)) := by
  unfold weightCartesianJet
  simp only [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, weightGeometryInputs_eval,
    chartGeometry_eval]
  exact weightChain_eval upper f ft fx ftt ftx fxx _ _ _ _

open Breakdown.CertCell.Instance Breakdown.CellCert.GivenFields
open scoped Topology
open private line line_deriv line_zero from Translation.WeightDerivativeJet
open private radialChartLine heightChartLine from Translation.PressureEvaluationGeometry

/-- Only the compact-radius length is shared by the two chart definitions. -/
def weightShape (P : ChartParams) : ShapeParams := ⟨P.L0,0,fun _ => 0,⟨0,0,0⟩⟩

theorem radialJet_first_cartesian (P : ChartParams) (y u : Space) (hL : 0 < P.L0) (hy : y ≠ 0) :
    (radialJet P).first y u = radialChartDirectional (weightShape P) y u := by
  have h := (radialJet_sound P hL).first y hy u
  simp_rw [radialJet_value] at h
  exact h.unique (radialChartLine (weightShape P) y u hL hy)

theorem heightJet_first_cartesian (upper : Bool) (y u : Space) (hy : y ≠ 0) :
    (heightJet upper).first y u = chartSign upper (heightChartDirectional y u) := by
  have h := (heightJet_sound upper).first y hy u
  cases upper with
  | true =>
    simp only [heightJet_value, ite_true] at h
    exact h.unique (heightChartLine y u hy)
  | false =>
    simp only [heightJet_value, Bool.false_eq_true, ite_false] at h
    exact h.unique (heightChartLine y u hy).neg

private theorem line_eventually_nonzero (y v : Space) (hy : y ≠ 0) :
    ∀ᶠ a : ℝ in 𝓝 0, line y v a ≠ 0 := by
  have near := (line_deriv y v).continuousAt.tendsto
  rw [line_zero] at near
  exact near.eventually (nonOrigin_open.mem_nhds hy)

theorem radialJet_second_cartesian (P : ChartParams) (y u v : Space) (hL : 0 < P.L0) (hy : y ≠ 0) :
    (radialJet P).second y u v = radialChartMixed (weightShape P) y v u := by
  apply ((radialJet_sound P hL).second y hy u v).unique
  apply (hasDerivAt_radialChartDirectional_line (weightShape P) y v u hL hy).congr_of_eventuallyEq
  exact (line_eventually_nonzero y v hy).mono (fun a ha => radialJet_first_cartesian P _ u hL ha)

theorem heightJet_second_cartesian (upper : Bool) (y u v : Space) (hy : y ≠ 0) :
    (heightJet upper).second y u v = chartSign upper (heightChartMixed y v u) := by
  apply ((heightJet_sound upper).second y hy u v).unique
  have h : HasDerivAt (fun a => chartSign upper (heightChartDirectional (line y v a) u))
      (chartSign upper (heightChartMixed y v u)) 0 := by
    cases upper
    · exact (hasDerivAt_heightChartDirectional_line y v u hy).neg
    · exact hasDerivAt_heightChartDirectional_line y v u hy
  apply h.congr_of_eventuallyEq
  exact (line_eventually_nonzero y v hy).mono (fun a ha => heightJet_first_cartesian upper _ u ha)

end
end AlpogeBuckmaster.Translation.WeightEnclosure
