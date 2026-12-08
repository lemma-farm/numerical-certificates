import PaperDefinitions
import Certificate.ChartBoundPoint
import Auxiliary.CellRows
import Auxiliary.Displacement
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode Breakdown
open Breakdown.CellCert.GivenFields (ChartParams chartT heightRatio)
open private sumPositions lookup from NumericalCertificates.Real
open private withInputs inputRefs liftRefs withBound withVars scalarSlot from NumericalCertificates.DSL
open private posFlag zeroFlag from Certificate.ChartBoundPoint
noncomputable section

theorem boundCoordinates_eval (length origin : Fin width) (w : Tensor (CVec width))
    (y : Space) (P : ChartParams) (hL : P.L0 = (w (vecCoord length)).re) :
    (boundCoordinates length origin).eval (.cons w (.cons (fun u => y (u 0)) .nil)) =
      .cons (fun _ => ‖y‖) (.cons (fun _ => y 2) (.cons (fun _ => chartT P y)
        (.cons (fun _ => heightRatio y) (.cons (fun _ => -heightRatio y)
          (.cons (fun _ => (w (vecCoord origin)).re) .nil))))) := by
  let v : Tensor (Vec 3) := fun u => y (u 0)
  let read (i : Fin width) : Tensor R0 := (CellRows.endpoint (.here : Slot [CVec width] _) i.val).eval (.cons w .nil)
  let sq := (ShiftEnclosure.normSq (.here : Slot [Vec 3] _)).eval (.cons v .nil)
  let r : Tensor R0 := fun _ => ∑ a : Coord [], Real.sqrt (sq a)
  let z : Tensor R0 := fun _ => ∑ a : Coord [3], (((if ((a 0).val : ℤ)-2=0 then 1 else 0 : ℤ) : ℝ)*v a)
  let t : Tensor R0 := fun _ => ∑ a : Coord [], ∑ b : Coord [], r a/(r a+read length b)
  let x : Tensor R0 := fun _ => ∑ a : Coord [], ∑ b : Coord [], z a/r b
  let negX : Tensor R0 := fun _ => ∑ a : Coord [], -x a
  change Tuple.cons r (.cons z (.cons t (.cons x (.cons negX (.cons (read origin) .nil))))) = _
  have value (i : Fin width) (a : Coord []) : read i a = (w (vecCoord i)).re :=
    CellRows.endpoint_eval (.here : Slot [CVec width] _) (.cons w .nil) i a
  have square (a : Coord []) : sq a = ‖y‖^2 :=
    ShiftEnclosure.normSq_eval (.here : Slot [Vec 3] _) (.cons v .nil) y (fun _ => rfl) a
  have radius (a : Coord []) : r a = ‖y‖ := by simp [r,square,Real.sqrt_sq (norm_nonneg y),Coord]
  have height (a : Coord []) : z a = y 2 := sum_delta_vector_fin v (2 : Fin 3)
  have frac (a : Coord []) : x a = heightRatio y := by simp [x,height,radius,heightRatio,Coord]
  have compact (a : Coord []) : t a = chartT P y := by simp [t,radius,value,chartT,hL,Coord]
  have negFrac (a : Coord []) : negX a = -heightRatio y := by simp [negX,frac,Coord]
  rw [show negX = _ from funext negFrac,show t = _ from funext compact,show x = _ from funext frac,
    show r = _ from funext radius,show z = _ from funext height,show read origin = _ from funext (value origin)]

private theorem boundPower_eval (a : Expr V .real) (p : ℤ) (env : ∀ {k}, V k → Scalar k) :
    (boundPower a p).eval env = (a.eval env : ℝ)^p := by
  cases p with
  | ofNat n => rfl
  | negSucc n =>
    change 1 / (a.eval env : ℝ)^(n+1) = _
    simp [zpow_negSucc,one_div]

private theorem combines (r z t o u l : ℝ) (p d : ℤ) :
    (1-r/r)*o+(1-(1-r/r))*t^p*((1-t)^d*
      (((|z|+z)/(2*|z|))*u+((|-z|+ -z)/(2*|-z|))*l+(1-z/z)*((u+l-|u-l|)/2))) =
    if r = 0 then o else t^p*((1-t)^d*(if z=0 then min u l else if 0<z then u else l)) := by
  by_cases hr : r = 0
  · simp [hr]
  simp only [hr,if_false,div_self hr,sub_self,zero_mul,sub_zero,one_mul,zero_add]
  congr 2
  rcases lt_trichotomy z 0 with hz | hz | hz
  · simp [hz, hz.ne, hz.not_gt,abs_of_neg hz,abs_neg,div_self hz.ne]
    field_simp [hz.ne]
    ring
  · simp [hz]
    rcases le_total u l with h | h
    · simp [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · simp [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
  · simp [hz,hz.ne',abs_of_pos hz,abs_neg,div_self hz.ne']
    field_simp [hz.ne']
    ring

private theorem boundValueExpr_eval (p d : ℤ) (r z t o u l : Expr V .real)
    (env : ∀ {k}, V k → Scalar k) :
    (boundValueExpr p d r z t o u l).eval env =
      if r.eval env = 0 then o.eval env else (t.eval env : ℝ)^p*
        ((1-t.eval env)^d*(if z.eval env=0 then min (u.eval env : ℝ) (l.eval env)
          else if 0<z.eval env then u.eval env else l.eval env)) := by
  have add (a b : Expr V .real) : (a + b).eval env = (a.eval env : ℝ) + b.eval env := rfl
  have sub (a b : Expr V .real) : (a - b).eval env = (a.eval env : ℝ) - b.eval env := rfl
  have mul (a b : Expr V .real) : (a * b).eval env = (a.eval env : ℝ) * b.eval env := rfl
  have div (a b : Expr V .real) : (a / b).eval env = (a.eval env : ℝ) / b.eval env := rfl
  have neg (a : Expr V .real) : (-a).eval env = -(a.eval env : ℝ) := rfl
  have one : (1 : Expr V .real).eval env = (1 : ℝ) := rfl
  have two : (2 : Expr V .real).eval env = (2 : ℝ) := rfl
  simp only [boundValueExpr,posFlag,zeroFlag,add,sub,mul,div,neg,one,two,Expr.eval_magnitude_real,boundPower_eval]
  exact combines _ _ _ _ _ _ _ _

theorem combineChartBound_eval (p d : ℤ) (r z t o u l : ℝ) :
    (combineChartBound p d).eval (.cons (fun _ => r) (.cons (fun _ => z) (.cons (fun _ => t)
      (.cons (fun _ => o) (.cons (fun _ => u) (.cons (fun _ => l) .nil)))))) =
    .cons (fun _ => if r = 0 then o else t^p*((1-t)^d*(if z=0 then min u l else if 0<z then u else l))) .nil := by
  apply congrArg (fun f : Tensor R0 => Tuple.cons f (.nil : Tuple Tensor []))
  funext a
  simp only [withVars,withBound,scalarSlot,TensorMap.eval,Step.eval,selectTensors,sumPositions,boundValueExpr_eval,Expr.eval,lookup,Tuple.get]
  simp [Coord]

end
end AlpogeBuckmaster.Translation.WeightEnclosure
