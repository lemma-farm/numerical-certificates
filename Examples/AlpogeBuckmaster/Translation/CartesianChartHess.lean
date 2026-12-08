import Certificate.CartesianChartHess
import Translation.CartesianChartJet

namespace AlpogeBuckmaster.Translation.ProfileKey
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellCert.GivenFields (heightRatio)
open PressureShape
open private line line_hasDerivAt alongLine from Translation.PressureEvaluationDifferential
open private line_zero radiusLine coordinateLine from Translation.PressureEvaluationGeometry
open Filter
open scoped Topology
noncomputable section

theorem contDiffAt_chartCoord (P : ShapeParams) {y : Space} {n : WithTop ℕ∞}
    (hL : 0 < P.chartLength) (hy : y ≠ 0) : ContDiffAt ℝ n (chartCoord P) y := by
  have hr : ContDiffAt ℝ n (fun z : Space => ‖z‖) y := contDiffAt_norm ℝ hy
  exact hr.div (hr.add contDiffAt_const) (add_pos_of_nonneg_of_pos (norm_nonneg y) hL).ne'

theorem contDiffAt_heightRatio {y : Space} {n : WithTop ℕ∞} (hy : y ≠ 0) :
    ContDiffAt ℝ n heightRatio y :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.div
    (contDiffAt_norm ℝ hy) (norm_ne_zero_iff.mpr hy)

private def radiusDirectional (y v : Space) : ℝ := inner ℝ y v / ‖y‖

private def radiusMixed (y v w : Space) : ℝ :=
  (inner ℝ v w - radiusDirectional y v * radiusDirectional y w)/‖y‖

def radialChartMixed (P : ShapeParams) (y v w : Space) : ℝ :=
  P.chartLength * radiusMixed y v w / (‖y‖+P.chartLength)^2 -
    2*P.chartLength*radiusDirectional y v*radiusDirectional y w/(‖y‖+P.chartLength)^3

def heightChartMixed (y v w : Space) : ℝ :=
  (w 2 * radiusDirectional y v - v 2 * radiusDirectional y w - y 2 * radiusMixed y v w -
    heightChartDirectional y w*(2*‖y‖*radiusDirectional y v))/‖y‖^2

theorem hasDerivAt_inner_line (y v w : Space) :
    HasDerivAt (fun a => inner ℝ (line y v a) w) (inner ℝ v w) 0 := by
  simpa only [inner_zero_right, zero_add] using
    (line_hasDerivAt y v).inner ℝ (hasDerivAt_const (0 : ℝ) w)

private theorem radiusDirectionalLine (y v w : Space) (hy : y ≠ 0) :
    HasDerivAt (fun a => radiusDirectional (line y v a) w) (radiusMixed y v w) 0 := by
  have hr := radiusLine y v hy
  have hn := norm_ne_zero_iff.mpr hy
  have h := (hasDerivAt_inner_line y v w).div hr (by rwa [line_zero])
  rw [line_zero] at h
  convert h using 1 <;> try rfl
  unfold radiusMixed radiusDirectional
  field_simp

theorem hasDerivAt_radialChartDirectional_line (P : ShapeParams) (y v w : Space)
    (hL : 0 < P.chartLength) (hy : y ≠ 0) :
    HasDerivAt (fun a => radialChartDirectional P (line y v a) w) (radialChartMixed P y v w) 0 := by
  have hr := radiusLine y v hy
  have den : ‖y‖+P.chartLength ≠ 0 := (add_pos_of_nonneg_of_pos (norm_nonneg y) hL).ne'
  have h := ((radiusDirectionalLine y v w hy).const_mul P.chartLength).div
    ((hr.add_const P.chartLength).fun_pow 2) (by rw [line_zero]; exact pow_ne_zero _ den)
  rw [line_zero] at h
  convert h using 1 <;> try rfl
  unfold radialChartMixed
  change _ = (_ - _ * (2 * (‖y‖+P.chartLength)^1 * radiusDirectional y v)) /
    ((‖y‖+P.chartLength)^2)^2
  field_simp [den]

theorem hasDerivAt_heightChartDirectional_line (y v w : Space) (hy : y ≠ 0) :
    HasDerivAt (fun a => heightChartDirectional (line y v a) w) (heightChartMixed y v w) 0 := by
  have hr := radiusLine y v hy
  have hn := norm_ne_zero_iff.mpr hy
  have h := ((hr.const_mul (w 2)).sub
    ((coordinateLine y v 2).mul (radiusDirectionalLine y v w hy))).div (hr.fun_pow 2)
      (by rw [line_zero]; exact pow_ne_zero _ hn)
  simp only [Pi.sub_apply, Pi.mul_apply, line_zero] at h
  convert h using 1 <;> try rfl
  unfold heightChartMixed heightChartDirectional radiusDirectional
  field_simp
  ring

private theorem radiusDirectional_diff (y w : Space) (hy : y ≠ 0) :
    DifferentiableAt ℝ (fun z => radiusDirectional z w) y := by
  have hi : DifferentiableAt ℝ (fun z : Space => inner ℝ z w) y :=
    (differentiableAt_id (𝕜 := ℝ)).inner ℝ (differentiableAt_const w)
  have hr : DifferentiableAt ℝ (fun z : Space => ‖z‖) y :=
    (contDiffAt_norm ℝ hy : ContDiffAt ℝ 1 norm y).differentiableAt one_ne_zero
  simp only [radiusDirectional,div_eq_mul_inv]
  exact hi.mul (hr.inv (norm_ne_zero_iff.mpr hy))

theorem fderiv_radialChartDirectional_apply (P : ShapeParams) (y v w : Space)
    (hL : 0 < P.chartLength) (hy : y ≠ 0) :
    fderiv ℝ (fun z => radialChartDirectional P z w) y v = radialChartMixed P y v w := by
  have hr := (contDiffAt_norm ℝ hy : ContDiffAt ℝ 1 norm y).differentiableAt one_ne_zero
  have den : ‖y‖+P.chartLength ≠ 0 := (add_pos_of_nonneg_of_pos (norm_nonneg y) hL).ne'
  have dDen : DifferentiableAt ℝ (fun z : Space => (‖z‖+P.chartLength)^2) y :=
    (hr.add_const P.chartLength).pow 2
  have hn := (radiusDirectional_diff y w hy).const_mul P.chartLength
  have hd : DifferentiableAt ℝ (fun z => radialChartDirectional P z w) y := by
    simp only [radialChartDirectional,div_eq_mul_inv]
    exact hn.mul (dDen.inv (pow_ne_zero _ den))
  exact (alongLine hd v).unique (hasDerivAt_radialChartDirectional_line P y v w hL hy)

theorem fderiv_heightChartDirectional_apply (y v w : Space) (hy : y ≠ 0) :
    fderiv ℝ (fun z => heightChartDirectional z w) y v = heightChartMixed y v w := by
  have hr := (contDiffAt_norm ℝ hy : ContDiffAt ℝ 1 norm y).differentiableAt one_ne_zero
  have dDen : DifferentiableAt ℝ (fun z : Space => ‖z‖^2) y := hr.pow 2
  have hn := (hr.const_mul (w 2)).sub ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt.mul
    (radiusDirectional_diff y w hy))
  have hd : DifferentiableAt ℝ (fun z => heightChartDirectional z w) y := by
    simp only [heightChartDirectional,div_eq_mul_inv]
    exact hn.mul (dDen.inv (pow_ne_zero _ (norm_ne_zero_iff.mpr hy)))
  exact (alongLine hd v).unique (hasDerivAt_heightChartDirectional_line y v w hy)

theorem fderiv_chartCoord_mixed_apply (P : ShapeParams) (y v w : Space)
    (hL : 0 < P.chartLength) (hy : y ≠ 0) :
    fderiv ℝ (fun z => fderiv ℝ (chartCoord P) z w) y v = radialChartMixed P y v w := by
  have near : ∀ᶠ z : Space in 𝓝 y, z ≠ 0 := isClosed_singleton.isOpen_compl.mem_nhds hy
  have eq : (fun z => fderiv ℝ (chartCoord P) z w) =ᶠ[𝓝 y]
      (fun z => radialChartDirectional P z w) :=
    near.mono (fun z hz => fderiv_chartCoord_apply P z w hL hz)
  rw [eq.fderiv_eq, fderiv_radialChartDirectional_apply P y v w hL hy]

theorem fderiv_heightRatio_mixed_apply (y v w : Space) (hy : y ≠ 0) :
    fderiv ℝ (fun z => fderiv ℝ heightRatio z w) y v = heightChartMixed y v w := by
  have near : ∀ᶠ z : Space in 𝓝 y, z ≠ 0 := isClosed_singleton.isOpen_compl.mem_nhds hy
  have eq : (fun z => fderiv ℝ heightRatio z w) =ᶠ[𝓝 y]
      (fun z => heightChartDirectional z w) :=
    near.mono (fun z hz => fderiv_heightRatio_apply z w hz)
  rw [eq.fderiv_eq, fderiv_heightChartDirectional_apply y v w hy]

def angularMixed (y v w : Space) : ℝ :=
  let q := y 0^2+y 1^2
  ((v 0*w 1-v 1*w 0)*q-(y 0*w 1-y 1*w 0)*(2*(y 0*v 0+y 1*v 1)))/q^2

theorem hasDerivAt_angularDirectional_line (y v w : Space)
    (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0) :
    HasDerivAt (fun a => angularDirectional (line y v a) w) (angularMixed y v w) 0 := by
  have qNZ : y 0^2+y 1^2 ≠ 0 := (show 0 < y 0^2+y 1^2 from by
    rcases offAxis with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)).ne'
  have z := coordinateLine y v 0
  have o := coordinateLine y v 1
  have h := ((z.mul_const (w 1)).sub (o.mul_const (w 0))).div ((z.fun_pow 2).add (o.fun_pow 2))
    (by simpa only [Pi.add_apply,line_zero] using qNZ)
  simp only [Pi.sub_apply, Pi.add_apply, line_zero] at h
  convert h using 1 <;> try rfl
  unfold angularMixed
  ring

open private chartHessInputs chartHessScalars directionDot heightEntry logRadiusInputs logRadiusScalars
  angularInputs angularScalars planeDot planeCross from Certificate.CartesianChartHess
open private sumPositions lookup from NumericalCertificates.Real
open private withInputs inputRefs liftRefs withBound withVars scalarSlot restrictIndex from NumericalCertificates.DSL

private theorem sum_scalar (a : ℝ) : (∑ _ : Coord [], a) = a := by simp [Coord]

private def gate (i j : ℤ) : ℝ := ((if i-j=0 then 1 else 0 : ℤ) : ℝ)

private theorem dot_eval (y v : Space) :
    (∑ i : Coord [3], ∑ j : Coord [3], y (i 0) * v (j 0) * gate (i 0).val (j 0).val) =
      inner ℝ y v := by
  simp only [sumVector,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three]
  norm_num [gate,vecCoord]

private theorem height_eval (y : Space) :
    (∑ i : Coord [3], gate (i 0).val 2 * y (i 0)) = y 2 :=
  sum_delta_vector_fin (ShiftEnclosure.vectorTensor y) (2 : Fin 3)

private theorem planeDot_eval (y v : Space) :
    (∑ i : Coord [3], ∑ j : Coord [3],
      (1-gate (i 0).val 2)*y (i 0)*v (j 0)*gate (i 0).val (j 0).val) =
      y 0*v 0+y 1*v 1 := by
  simp only [sumVector,Fin.sum_univ_three]
  norm_num [gate,vecCoord]

private theorem planeCross_eval (y v : Space) :
    (∑ i : Coord [3], ∑ j : Coord [3],
      (gate (i 0).val 0*gate (j 0).val 1-gate (i 0).val 1*gate (j 0).val 0)*y (i 0)*v (j 0)) =
      y 0*v 1-y 1*v 0 := by
  simp only [sumVector,Fin.sum_univ_three]
  norm_num [gate,vecCoord]
  ring

section
variable {V : Kind → Type} (e : ∀ {k}, V k → Scalar k)

private theorem eval_add (a b : Expr V .real) : (a+b).eval e = a.eval e+b.eval e := rfl
private theorem eval_sub (a b : Expr V .real) : (a-b).eval e = a.eval e-b.eval e := rfl
private theorem eval_mul (a b : Expr V .real) : (a*b).eval e = a.eval e*b.eval e := rfl
private theorem eval_div (a b : Expr V .real) : (a/b).eval e = a.eval e/b.eval e := rfl
private theorem eval_pow (a : Expr V .real) (n : ℕ) : (a^n).eval e = a.eval e^n := rfl
private theorem eval_one : (1 : Expr V .real).eval e = 1 := by
  change ((1 : ℤ) : ℝ) = 1
  exact Int.cast_one
private theorem eval_two : (2 : Expr V .real).eval e = 2 := by simp [OfNat.ofNat, Expr.eval]
end

local macro "expand_cartesian_hess" : tactic =>
  `(tactic| simp only [withInputs, inputRefs, liftRefs, withBound, withVars, scalarSlot,
    TensorMap.eval, Step.eval, selectTensors, Tuple.get, sumPositions, lookup, Expr.eval,
    restrictIndex, indexEq, Expr.fromInteger, eval_add, eval_sub, eval_mul, eval_div,
    eval_pow, eval_one, eval_two, Int.cast_natCast, Nat.cast_ofNat, sum_scalar])

theorem cartesianChartHess_eval (P : ShapeParams) (y v w : Space) :
    cartesianChartHess.eval (.cons (ShiftEnclosure.vectorTensor y)
      (.cons (ShiftEnclosure.vectorTensor v) (.cons (ShiftEnclosure.vectorTensor w)
        (.cons (fun _ => ‖y‖) (.cons (fun _ => P.chartLength) .nil))))) =
      .cons (fun _ => radialChartDirectional P y v) (.cons (fun _ => heightChartDirectional y v)
        (.cons (fun _ => radialChartDirectional P y w) (.cons (fun _ => heightChartDirectional y w)
          (.cons (fun _ => radialChartMixed P y v w) (.cons (fun _ => heightChartMixed y v w) .nil))))) := by
  let r := ‖y‖
  let L := P.chartLength
  let env : Tuple Tensor [Vec 3, Vec 3, Vec 3, R0, R0] :=
    .cons (ShiftEnclosure.vectorTensor y) (.cons (ShiftEnclosure.vectorTensor v)
      (.cons (ShiftEnclosure.vectorTensor w) (.cons (fun _ => r) (.cons (fun _ => L) .nil))))
  have inputs : chartHessInputs.eval env =
      .cons (fun _ => inner ℝ y v) (.cons (fun _ => inner ℝ y w) (.cons (fun _ => inner ℝ v w)
        (.cons (fun _ => y 2) (.cons (fun _ => v 2) (.cons (fun _ => w 2)
          (.cons (fun _ => r) (.cons (fun _ => L) .nil))))))) := by
    unfold chartHessInputs directionDot heightEntry
    dsimp only [env]
    expand_cartesian_hess
    change Tuple.cons (F := Tensor) (a := R0)
      (fun _ => ∑ i : Coord [3], ∑ j : Coord [3], y (i 0) * v (j 0) * gate (i 0).val (j 0).val)
      (.cons (a := R0) (fun _ => ∑ i : Coord [3], ∑ j : Coord [3], y (i 0) * w (j 0) * gate (i 0).val (j 0).val)
        (.cons (a := R0) (fun _ => ∑ i : Coord [3], ∑ j : Coord [3], v (i 0) * w (j 0) * gate (i 0).val (j 0).val)
          (.cons (a := R0) (fun _ => ∑ i : Coord [3], gate (i 0).val 2 * y (i 0))
            (.cons (a := R0) (fun _ => ∑ i : Coord [3], gate (i 0).val 2 * v (i 0))
              (.cons (a := R0) (fun _ => ∑ i : Coord [3], gate (i 0).val 2 * w (i 0)) _))))) = _
    simp only [dot_eval,height_eval]
  change cartesianChartHess.eval env = _
  rw [cartesianChartHess,TensorMap.pipeMaps_eval,inputs]
  unfold chartHessScalars
  expand_cartesian_hess
  rfl

theorem cartesianLogRadiusHess_eval (y v w : Space) :
    cartesianLogRadiusHess.eval (.cons (ShiftEnclosure.vectorTensor y)
      (.cons (ShiftEnclosure.vectorTensor v) (.cons (ShiftEnclosure.vectorTensor w)
        (.cons (fun _ => ‖y‖) .nil)))) =
      .cons (fun _ => inner ℝ y v/‖y‖^2) (.cons (fun _ => inner ℝ y w/‖y‖^2)
        (.cons (fun _ => inner ℝ v w/‖y‖^2-2*inner ℝ y v*inner ℝ y w/‖y‖^4) .nil)) := by
  let env : Tuple Tensor [Vec 3, Vec 3, Vec 3, R0] :=
    .cons (ShiftEnclosure.vectorTensor y) (.cons (ShiftEnclosure.vectorTensor v)
      (.cons (ShiftEnclosure.vectorTensor w) (.cons (fun _ => ‖y‖) .nil)))
  have inputs : logRadiusInputs.eval env =
      .cons (fun _ => inner ℝ y v) (.cons (fun _ => inner ℝ y w)
        (.cons (fun _ => inner ℝ v w) (.cons (fun _ => ‖y‖) .nil))) := by
    unfold logRadiusInputs directionDot
    dsimp only [env]
    expand_cartesian_hess
    change Tuple.cons (F := Tensor) (a := R0)
      (fun _ => ∑ i : Coord [3], ∑ j : Coord [3], y (i 0) * v (j 0) * gate (i 0).val (j 0).val)
      (.cons (a := R0) (fun _ => ∑ i : Coord [3], ∑ j : Coord [3], y (i 0) * w (j 0) * gate (i 0).val (j 0).val)
        (.cons (a := R0) (fun _ => ∑ i : Coord [3], ∑ j : Coord [3], v (i 0) * w (j 0) * gate (i 0).val (j 0).val)
          _)) = _
    simp only [dot_eval]
  change cartesianLogRadiusHess.eval env = _
  rw [cartesianLogRadiusHess,TensorMap.pipeMaps_eval,inputs]
  unfold logRadiusScalars
  expand_cartesian_hess
  rfl

theorem cartesianAngularHess_eval (y v w : Space) :
    cartesianAngularHess.eval (.cons (ShiftEnclosure.vectorTensor y)
      (.cons (ShiftEnclosure.vectorTensor v) (.cons (ShiftEnclosure.vectorTensor w) .nil))) =
      .cons (fun _ => angularDirectional y v) (.cons (fun _ => angularDirectional y w)
        (.cons (fun _ => angularMixed y v w) .nil)) := by
  let env : Tuple Tensor [Vec 3, Vec 3, Vec 3] :=
    .cons (ShiftEnclosure.vectorTensor y) (.cons (ShiftEnclosure.vectorTensor v)
      (.cons (ShiftEnclosure.vectorTensor w) .nil))
  have inputs : angularInputs.eval env =
      .cons (fun _ => y 0*y 0+y 1*y 1) (.cons (fun _ => y 0*v 0+y 1*v 1)
        (.cons (fun _ => y 0*v 1-y 1*v 0) (.cons (fun _ => y 0*w 1-y 1*w 0)
          (.cons (fun _ => v 0*w 1-v 1*w 0) .nil)))) := by
    unfold angularInputs planeDot planeCross
    dsimp only [env]
    expand_cartesian_hess
    change Tuple.cons (F := Tensor) (a := R0)
      (fun _ => ∑ i : Coord [3], ∑ j : Coord [3],
        (1-gate (i 0).val 2)*y (i 0)*y (j 0)*gate (i 0).val (j 0).val)
      (.cons (a := R0) (fun _ => ∑ i : Coord [3], ∑ j : Coord [3],
        (1-gate (i 0).val 2)*y (i 0)*v (j 0)*gate (i 0).val (j 0).val)
        (.cons (a := R0) (fun _ => ∑ i : Coord [3], ∑ j : Coord [3],
          (gate (i 0).val 0*gate (j 0).val 1-gate (i 0).val 1*gate (j 0).val 0)*y (i 0)*v (j 0))
          (.cons (a := R0) (fun _ => ∑ i : Coord [3], ∑ j : Coord [3],
            (gate (i 0).val 0*gate (j 0).val 1-gate (i 0).val 1*gate (j 0).val 0)*y (i 0)*w (j 0))
            (.cons (a := R0) (fun _ => ∑ i : Coord [3], ∑ j : Coord [3],
              (gate (i 0).val 0*gate (j 0).val 1-gate (i 0).val 1*gate (j 0).val 0)*v (i 0)*w (j 0))
             .nil)))) = _
    simp only [planeDot_eval,planeCross_eval]
  change cartesianAngularHess.eval env = _
  rw [cartesianAngularHess,TensorMap.pipeMaps_eval,inputs]
  unfold angularScalars
  expand_cartesian_hess
  simp only [angularDirectional,angularMixed,pow_two]
  rfl

end
end AlpogeBuckmaster.Translation.ProfileKey
