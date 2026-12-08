import Certificate.WeightEnclosureScalarEvaluation
import Translation.ChartStepLookup
import Translation.JetSelectedIndex
import Translation.ChartBoundPoint
import Translation.WeightEnclosureNonnegative

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode Splines PlaneJoins Breakdown
open Breakdown.CellCert.GivenFields (ChartParams chartT heightRatio Spline cellIndex)
open TensorMap (pipeMaps_eval pairMaps_eval)
open private sumPositions lookup from NumericalCertificates.Real
open private withVars scalarSlot from NumericalCertificates.DSL
noncomputable section

theorem polynomialValues_eval (tk : Tensor (Vec (nt+1))) (xk : Tensor (Vec (nx+1)))
    (c : Tensor (Coeffs nt nx dt dx)) (i : Fin nt) (j : Fin nx) (t x : ℝ) :
    ((polynomialValues nt nx dt dx).eval
      (.cons c (.cons (fun _ => t) (.cons (fun _ => x) .nil)))).get .here (pairCoord i j) =
      (MvPolynomial.eval ![(t : ℂ),(x : ℂ)] ((decodeHalf tk xk c).piece i j)).re := by
  change (∑ b : Coord [nt,nx,dt+1,dx+1], ∑ _ : Coord [], ∑ _ : Coord [],
    (c b).re * t^(b 2).val * x^(b 3).val * gate (k := .real) i.val (b 0).val *
      gate (k := .real) j.val (b 1).val) = _
  simp only [show ∀ r : ℝ, (∑ _ : Coord [], r) = r by intro; simp [Coord]]
  rw [sum_coord_cons]
  simp_rw [sum_coord_cons (s := [dt+1,dx+1]), sumMatrix]
  change (∑ a : Fin nt, ∑ b : Fin nx, ∑ p : Fin (dt+1), ∑ q : Fin (dx+1),
    (c (coeffCoord a b p q)).re * t^p.val * x^q.val * gate (k := .real) i.val a.val *
      gate (k := .real) j.val b.val) = _
  let v (a : Fin nt) (b : Fin nx) := ∑ p : Fin (dt+1), ∑ q : Fin (dx+1),
    (c (coeffCoord a b p q)).re * t^p.val * x^q.val
  have factor (a : Fin nt) (b : Fin nx) :
      (∑ p : Fin (dt+1), ∑ q : Fin (dx+1),
        (c (coeffCoord a b p q)).re * t^p.val * x^q.val * gate (k := .real) i.val a.val *
          gate (k := .real) j.val b.val) =
      v a b * gate (k := .real) i.val a.val * gate (k := .real) j.val b.val := by
    simp only [v,Finset.sum_mul]
  have select {d : ℕ} (k : Fin d) (f : Fin d → ℝ) :
      (∑ l, f l * gate (k := .real) k.val l.val) = f k := by
    simp [gate_real_fin,mul_ite]
  have inner (a : Fin nt) :
      (∑ b : Fin nx, v a b * gate (k := .real) i.val a.val * gate (k := .real) j.val b.val)
        = v a j * gate (k := .real) i.val a.val := select j _
  simp only [factor,inner,select]
  unfold v
  simp only [decodeHalf, i.isLt, j.isLt, dite_true, map_sum, map_mul, MvPolynomial.eval_C, map_pow,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

attribute [local irreducible] polynomialValues stepLookup

theorem scalarHalf_eval (tk : Tensor (Vec (nt+1))) (xk : Tensor (Vec (nx+1)))
    (c : Tensor (Coeffs nt nx dt dx)) (t x : ℝ) :
    (scalarHalf nt nx dt dx).eval
      (.cons tk (.cons xk (.cons c (.cons (fun _ => t) (.cons (fun _ => x) .nil))))) =
      .cons (fun _ => ((decodeHalf tk xk c).evalHalf t x).re) .nil := by
  simp only [scalarHalf, pipeMaps_eval, pairMaps_eval]
  let M := ((polynomialValues nt nx dt dx).eval (.cons c (.cons (fun _ => t)
    (.cons (fun _ => x) .nil)))).get .here
  have one {A : TensorTy} (w : Tuple Tensor [A]) : w = .cons (w.get .here) .nil := by
    cases w with | cons a w => cases w; rfl
  change (stepLookup nt nx).eval ((.cons tk (.cons xk .nil) : Tuple Tensor [Vec (nt+1),Vec (nx+1)]).append
    (((polynomialValues nt nx dt dx).eval _).append
      (.cons (fun _ => t) (.cons (fun _ => x) .nil)))) = _
  rw [one ((polynomialValues nt nx dt dx).eval _)]
  rw [one ((stepLookup nt nx).eval _)]
  refine congrArg (fun f : Tensor R0 => Tuple.cons f .nil) (funext fun o => ?_)
  change ((stepLookup nt nx).eval
    (.cons tk (.cons xk (.cons M (.cons (fun _ => t) (.cons (fun _ => x) .nil)))))).get .here o = _
  rw [stepLookup_eval]
  unfold Spline.evalHalf
  let i := cellIndex (List.ofFn (tk ∘ vecCoord)) t
  let j := cellIndex (List.ofFn (xk ∘ vecCoord)) x
  change stepMatrixValue M i j = (MvPolynomial.eval ![(t : ℂ),(x : ℂ)]
    ((decodeHalf tk xk c).piece i j)).re
  by_cases hi : i < nt <;> by_cases hj : j < nx
  · rw [show stepMatrixValue M i j = M (pairCoord ⟨i,hi⟩ ⟨j,hj⟩) by simp [stepMatrixValue,hi,hj]]
    exact polynomialValues_eval tk xk c ⟨i,hi⟩ ⟨j,hj⟩ t x
  all_goals simp [stepMatrixValue,decodeHalf,hi,hj]

private theorem scalarHalfValue_eval (decay : ℕ) (z t u l : Expr V .real)
    (env : ∀ {k}, V k → Scalar k) :
    (scalarHalfValue decay z t u l).eval env = (1-(t.eval env : ℝ))^decay *
      (if 0 ≤ (z.eval env : ℝ) then u.eval env else l.eval env) := by
  change (1-(t.eval env : ℝ))^decay *
      ((JetSpline.nonnegativeSide z).eval env*u.eval env+
        (1-(JetSpline.nonnegativeSide z).eval env)*l.eval env) = _
  rw [JetSpline.nonnegativeSide_eval]
  split <;> simp

private theorem combineScalarHalves_eval (decay : ℕ) (z t u l : ℝ) :
    (combineScalarHalves decay).eval (.cons (fun _ => z) (.cons (fun _ => t)
      (.cons (fun _ => u) (.cons (fun _ => l) .nil)))) =
      .cons (fun _ => (1-t)^decay * (if 0 ≤ z then u else l)) .nil := by
  apply congrArg (fun f : Tensor R0 => Tuple.cons f (.nil : Tuple Tensor []))
  funext o
  simp only [withVars,scalarSlot,Step.eval,selectTensors,sumPositions,
    scalarHalfValue_eval,Expr.eval,lookup,Tuple.get]
  simp [Coord]

attribute [local irreducible] scalarHalf combineScalarHalves boundCoordinates

set_option maxHeartbeats 400000 in
theorem chartScalarInput_eval (length : Fin width) (b : ScalarBlock width) (decay : ℕ)
    (w : Tensor (CVec width)) (y : Space) (P : ChartParams)
    (hL : P.L0 = (w (vecCoord length)).re) :
    (chartScalarInput length b decay).eval (.cons w (.cons (fun u => y (u 0)) .nil)) =
      .cons (fun _ => (decodeScalar b decay w).eval P y) .nil := by
  simp only [chartScalarInput, pipeMaps_eval, pairMaps_eval, boundCoordinates_eval length length w y P hL]
  have tables :
      (JoinedScalar.unpack b.radial b.upper b.lower b.radialDegree b.upperDegree b.lowerDegree).eval
        ((scalarArgs b).eval (.cons w (.cons (fun _ => 0) .nil))) = scalarTables b w := by
    rw [scalarArgs_eval]
    rfl
  erw [tables]
  let tab := scalarTables b w
  let tk := tab.get .here
  let xu := tab.get (.next .here)
  let xl := tab.get (.next (.next .here))
  let u := tab.get (.next (.next (.next .here)))
  let l := tab.get (.next (.next (.next (.next .here))))
  let t := chartT P y
  let x := heightRatio y
  have repr : tab = .cons tk (.cons xu (.cons xl (.cons u (.cons l
      (.cons (fun _ => 0) .nil))))) := scalarTables_slack b w (fun _ => 0)
  have a := scalarHalf_eval tk xu u t x
  have d := scalarHalf_eval tk xl l t (-x)
  have decoded := scalar_decode_eq b w decay
  rw [decoded]
  nth_rewrite 1 [show scalarTables b w = _ from repr]
  change (combineScalarHalves decay).eval ((.cons (fun _ => y 2) (.cons (fun _ => t) .nil) :
    Tuple Tensor [R0,R0]).append
      (((scalarHalf b.radial b.upper b.radialDegree b.upperDegree).eval
        (.cons tk (.cons xu (.cons u (.cons (fun _ => t) (.cons (fun _ => x) .nil)))))).append
      ((scalarHalf b.radial b.lower b.radialDegree b.lowerDegree).eval
        (.cons tk (.cons xl (.cons l (.cons (fun _ => t) (.cons (fun _ => -x) .nil)))))))) = _
  rw [a,d]
  exact combineScalarHalves_eval _ _ _ _ _

end
end AlpogeBuckmaster.Translation.WeightEnclosure
