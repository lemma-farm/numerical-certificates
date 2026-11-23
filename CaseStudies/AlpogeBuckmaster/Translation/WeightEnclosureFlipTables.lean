import Certificate.WeightEnclosureFlip
import Translation.WeightEnclosureBounds
import Translation.WeightEnclosureFlipGeometry
import Auxiliary.InstanceDataWeightMirror

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates ComplexNode
open Breakdown.CertCell.Instance (StepDatum)
open Breakdown.CertCell.ScalarShape (ChartBound)
noncomputable section

private theorem chartBoundOrigin_eval (a : ChartBoundLayout width) (w : Tensor (CVec width)) :
    ((chartBoundOrigin a).eval (.cons w .nil)).get .here = fun _ => readReal w a.origin := by
  funext o
  exact CellRows.endpoint_eval (.here : Slot [CVec width] _) (.cons w .nil) a.origin o

attribute [local irreducible] Region.Mem chartBoundOrigin

/-- The raw tests identify the entire decoded bound, including the value at
the origin and the coefficients outside the supported cell index ranges. -/
theorem chartBoundFlip_eq (a b : ChartBoundLayout width) (w : Tensor (CVec width))
    (pass : ∀ ε : ℝ, 0 < ε → (chartBoundFlipCheck a b).Mem w (slack ε)) :
    decodeChartBound a w = reflectedBound (decodeChartBound b w) := by
  let o : Coord [] := fun i => Fin.elim0 i
  have power : a.tPower = b.tPower := by
    by_contra h
    have bad := pass 1 zero_lt_one
    simp only [chartBoundFlipCheck, ite_eq_right h] at bad
    unfold InstanceDataWeightMirror.reject Region.Mem at bad
    have z : 0 < (0 : ℝ) := bad.1 o
    exact (lt_irrefl _ z)
  have checks (ε : ℝ) (he : 0 < ε) := pass ε he
  simp only [chartBoundFlipCheck, ite_eq_left power, Region.inter_mem] at checks
  have steps := InstanceDataWeightMirror.step_mirror a.step b.step w (fun ε he => (checks ε he).1)
  have step : (decodeStep b.step w).mirror = decodeStep a.step w :=
    congrArg StepDatum.mirror steps
  have origins := InstanceDataWeightMirror.equality_of_check (chartBoundOrigin a) (chartBoundOrigin b)
    w (fun ε he => (checks ε he).2)
  rw [chartBoundOrigin_eval a w, chartBoundOrigin_eval b w] at origins
  have originEq := congrFun origins o
  change (⟨decodeStep a.step w, a.tPower, readReal w a.origin⟩ : ChartBound) =
    ⟨(decodeStep b.step w).mirror, b.tPower, readReal w b.origin⟩
  rw [step, power, originEq]

end
end AlpogeBuckmaster.Translation.WeightEnclosure
