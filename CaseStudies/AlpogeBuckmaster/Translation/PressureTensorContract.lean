import Certificate.PressureTensor
import Translation.PlaneJoins

namespace AlpogeBuckmaster.Translation.PressureShape
open NumericalCertificates RealNode PlaneJoins
open ProfileKey (azimuthOrder)
open private pressureWeights pressureWeighted pressureReduce from Certificate.PressureTensor
open private sumPositions lookup from NumericalCertificates.Real
open private withInputs inputRefs liftRefs withBound withVars scalarSlot from NumericalCertificates.DSL
noncomputable section

def pressureWeight (k : PressureKey.Key) (t x : ℝ) : ℝ :=
  t^k.lowOrder * (1-t)^k.highOrder * (1-x^2)^k.axisOrder

def pressureWeightT (k : PressureKey.Key) (t x : ℝ) : ℝ :=
  ((k.lowOrder : ℝ) * t^(k.lowOrder-1) * (1-t)^k.highOrder -
    (k.highOrder : ℝ) * t^k.lowOrder * (1-t)^(k.highOrder-1)) * (1-x^2)^k.axisOrder

def pressureWeightX (k : PressureKey.Key) (t x : ℝ) : ℝ :=
  (-2) * x * (k.axisOrder : ℝ) * t^k.lowOrder * (1-t)^k.highOrder *
    (1-x^2)^(k.axisOrder-1)

/-- Weighted amplitude and its time and Cartesian derivatives, given the
unweighted polynomial jet and the chart and phase derivatives. -/
def contractResult (k : PressureKey.Key) (a at' ax z : ℂ) (slope t x : ℝ)
    (lr dt dx da : Tensor (Vec 3)) : Tuple Tensor Result :=
  let w := pressureWeight k t x
  let b := a * (w : ℂ)
  let bt := at' * (w : ℂ) + a * (pressureWeightT k t x : ℂ)
  let bx := ax * (w : ℂ) + a * (pressureWeightX k t x : ℂ)
  let time := 2 * Real.pi * (((2*k.timeLabel-k.azimuth : ℤ) : ℝ))
  let angular := (((azimuthOrder : ℤ)*k.azimuth : ℤ) : ℝ)
  .cons (fun _ => (z*b).re) (.cons (fun _ => (z*(time : ℂ)*Complex.I*b).re)
    (.cons (fun j => (z*(bt*(dt j : ℂ) + bx*(dx j : ℂ) +
      ((angular*da j+slope*lr j : ℝ) : ℂ)*Complex.I*b)).re) .nil))

private theorem sumScalar {M : Type} [AddCommMonoid M] (a : M) : (∑ _ : Coord [], a) = a := by
  simp [Coord]

private theorem imagScalar (a : ℝ) : (⟨0,a⟩ : ℂ) = (a : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

private theorem pressureWeights_eval (k : PressureKey.Key) (t x : ℝ) :
    (pressureWeights k).eval (.cons (fun _ => t) (.cons (fun _ => x) .nil)) =
      .cons (fun _ => pressureWeight k t x) (.cons (fun _ => pressureWeightT k t x)
        (.cons (fun _ => pressureWeightX k t x) .nil)) := by
  let w : ℝ := ∑ _ : Coord [], ∑ _ : Coord [], pressureWeight k t x
  let wt : ℝ := ∑ _ : Coord [], ∑ _ : Coord [],
    ((((k.lowOrder : ℤ) : ℝ) * t^(k.lowOrder-1) * (1-t)^k.highOrder -
      ((k.highOrder : ℤ) : ℝ) * t^k.lowOrder * (1-t)^(k.highOrder-1)) * (1-x^2)^k.axisOrder)
  let wx : ℝ := ∑ _ : Coord [], ∑ _ : Coord [],
    (-2) * x * ((k.axisOrder : ℤ) : ℝ) * t^k.lowOrder * (1-t)^k.highOrder *
      (1-x^2)^(k.axisOrder-1)
  change (Tuple.cons (fun _ => w) (.cons (fun _ => wt) (.cons (fun _ => wx) .nil)) :
    Tuple Tensor [R0,R0,R0]) = _
  simp only [w, wt, wx, sumScalar, Int.cast_natCast, pressureWeightT, pressureWeightX]

private theorem pressureWeighted_eval (a at' ax : ℂ) (w wt wx : ℝ) :
    pressureWeighted.eval (.cons (fun _ => a) (.cons (fun _ => at') (.cons (fun _ => ax)
      (.cons (fun _ => w) (.cons (fun _ => wt) (.cons (fun _ => wx) .nil)))))) =
      .cons (fun _ => a*(w : ℂ))
        (.cons (fun _ => at'*(w : ℂ)+a*(wt : ℂ)) (.cons (fun _ => ax*(w : ℂ)+a*(wx : ℂ)) .nil)) := by
  simp only [pressureWeighted, withInputs, inputRefs, liftRefs, withBound, withVars, scalarSlot,
    TensorMap.eval, Step.eval, selectTensors, Tuple.get, sumPositions, lookup, Expr.eval, sumScalar]

private theorem pressureReduce_eval (k : PressureKey.Key) (b bt bx z : ℂ) (slope : ℝ)
    (lr dt dx da : Tensor (Vec 3)) :
    let time := 2*Real.pi*(((2*k.timeLabel-k.azimuth : ℤ) : ℝ))
    let angular := (((azimuthOrder : ℤ)*k.azimuth : ℤ) : ℝ)
    (pressureReduce k).eval (.cons (fun _ => b) (.cons (fun _ => bt) (.cons (fun _ => bx)
      (.cons (fun _ => z) (.cons (fun _ => slope) (.cons lr (.cons dt (.cons dx (.cons da .nil))))))))) =
      .cons (fun _ => (z*b).re) (.cons (fun _ => (z*(time : ℂ)*Complex.I*b).re)
        (.cons (fun j => (z*(bt*(dt j : ℂ) + bx*(dx j : ℂ) +
          ((angular*da j+slope*lr j : ℝ) : ℂ)*Complex.I*b)).re) .nil)) := by
  intro time angular
  let value (_ : Coord []) : ℝ := ∑ _ : Coord [], ∑ _ : Coord [], (z*b).re
  let rate (_ : Coord []) : ℝ := ∑ _ : Coord [], ∑ _ : Coord [], (z*(⟨0,time⟩ : ℂ)*b).re
  let grad (j : Coord [3]) : ℝ :=
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
      ∑ r : Coord [3], ∑ u : Coord [3], ∑ v : Coord [3], ∑ h : Coord [3],
        (z*(bt*(dt u : ℂ)+bx*(dx v : ℂ)+
          (⟨0,angular*da h+slope*lr r⟩ : ℂ)*b)).re *
        gate (k := .real) (j 0).val (r 0).val * gate (k := .real) (j 0).val (u 0).val *
        gate (k := .real) (j 0).val (v 0).val * gate (k := .real) (j 0).val (h 0).val
  change (Tuple.cons value (.cons rate (.cons grad .nil)) : Tuple Tensor Result) = _
  have chart (j : Coord [3]) : vecCoord (j 0) = j := funext fun p =>
    Fin.cases rfl (fun q => Fin.elim0 q) p
  have grad_eq : grad = fun j => (z*(bt*(dt j : ℂ) + bx*(dx j : ℂ) +
      ((angular*da j+slope*lr j : ℝ) : ℂ)*Complex.I*b)).re := by
    funext j
    simp only [grad, sumScalar, sumVector]
    change (∑ r : Fin 3, ∑ u : Fin 3, ∑ v : Fin 3, ∑ h : Fin 3,
      (z*(bt*(dt (vecCoord u) : ℂ)+bx*(dx (vecCoord v) : ℂ)+
        (⟨0,angular*da (vecCoord h)+slope*lr (vecCoord r)⟩ : ℂ)*b)).re *
      gate (k := .real) (j 0).val r.val * gate (k := .real) (j 0).val u.val *
      gate (k := .real) (j 0).val v.val * gate (k := .real) (j 0).val h.val) = _
    simp only [gate_real_fin, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, chart, imagScalar]
  simp only [value, rate, grad_eq, sumScalar, imagScalar, mul_assoc]

/-- The pressure contraction evaluates the explicit weighted jet formulas. -/
theorem pressureContract_eval (k : PressureKey.Key) (a at' ax z : ℂ) (slope t x : ℝ)
    (lr dt dx da : Tensor (Vec 3)) :
    (pressureContract k).eval (.cons (fun _ => a) (.cons (fun _ => at') (.cons (fun _ => ax)
      (.cons (fun _ => z) (.cons (fun _ => slope) (.cons (fun _ => t) (.cons (fun _ => x)
        (.cons lr (.cons dt (.cons dx (.cons da .nil))))))))))) =
      contractResult k a at' ax z slope t x lr dt dx da := by
  unfold pressureContract
  simp only [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  let chart : Tuple Tensor [R0,R0] := .cons (fun _ => t) (.cons (fun _ => x) .nil)
  let amp : Tuple Tensor [ProfileKey.C0,ProfileKey.C0,ProfileKey.C0] :=
    .cons (fun _ => a) (.cons (fun _ => at') (.cons (fun _ => ax) .nil))
  let phase : Tuple Tensor ([ProfileKey.C0,R0] ++ Directions) :=
    .cons (fun _ => z) (.cons (fun _ => slope) (.cons lr (.cons dt (.cons dx (.cons da .nil)))))
  change (pressureReduce k).eval ((pressureWeighted.eval
    (amp.append ((pressureWeights k).eval chart))).append phase) = _
  rw [show (pressureWeights k).eval chart = _ from pressureWeights_eval k t x]
  change (pressureReduce k).eval ((pressureWeighted.eval (.cons (fun _ => a)
    (.cons (fun _ => at') (.cons (fun _ => ax) (.cons (fun _ => pressureWeight k t x)
      (.cons (fun _ => pressureWeightT k t x) (.cons (fun _ => pressureWeightX k t x) .nil))))))).append phase) = _
  rw [pressureWeighted_eval]
  exact pressureReduce_eval k _ _ _ z slope lr dt dx da

end
end AlpogeBuckmaster.Translation.PressureShape
