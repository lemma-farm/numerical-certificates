import Certificate.WeightCartesianTableJet
import Translation.WeightCartesianJet
import Translation.WeightPartialJet
import Translation.WeightDerivativeEvaluation

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode Splines Breakdown Breakdown.CertCell.Instance Breakdown.CellCert.GivenFields
open private tablePartials from Certificate.WeightCartesianTableJet
noncomputable section

/-- The Cartesian compiler computes the table cell's exact gradient and Hessian. -/
theorem weightCartesianJet_tableCell (P : ChartParams) (d : ℕ) (upper : Bool)
    (c : Tensor (Coeffs nt nx dt dx)) (i : Fin nt) (j : Fin nx) (y : Space)
    (hL : 0 < P.L0) (hy : y ≠ 0) :
    let t := (radialJet P).value y
    let x := (heightJet upper).value y
    let p (ot ox : ℕ) := weightChartPartial c i j d ot ox t x
    let J := tableCell P d upper c i.val j.val
    (weightCartesianJet upper).eval
      (weightCartesianInputs (p 0 0) (p 1 0) (p 0 1) (p 2 0) (p 1 1) (p 0 2) y P.L0) =
      .cons (fun _ => J.value y) (.cons (fun a => jetGradient J y (a 0))
        (.cons (fun a => jetHessian J y (a 0) (a 1)) .nil)) := by
  intro t x p J
  rw [show P.L0 = (weightShape P).chartLength from rfl, weightCartesianJet_eval upper (weightShape P)]
  simp only [J, jetGradient, jetHessian, tableCell_partial_value, tableCell_partial_first,
    tableCell_partial_second, radialJet_first_cartesian P y _ hL hy,
    heightJet_first_cartesian upper y _ hy, radialJet_second_cartesian P y _ _ hL hy,
    heightJet_second_cartesian upper y _ _ hy]
  rfl

theorem weightTableCartesianJet_eval (P : ChartParams) (d : ℕ) (upper : Bool)
    (c : Tensor (Coeffs nt nx dt dx)) (i : Fin nt) (j : Fin nx) (y : Space)
    (hL : 0 < P.L0) (hy : y ≠ 0) :
    let t := (radialJet P).value y
    let x := (heightJet upper).value y
    let J := tableCell P d upper c i.val j.val
    (weightTableCartesianJet (dt := dt) (dx := dx) d upper i j).eval
      (.cons c (.cons (fun _ => t) (.cons (fun _ => x)
        (.cons (ShiftEnclosure.vectorTensor y) (.cons (fun _ => P.L0) .nil))))) =
      .cons (fun _ => J.value y) (.cons (fun a => jetGradient J y (a 0))
        (.cons (fun a => jetHessian J y (a 0) (a 1)) .nil)) := by
  intro t x J
  unfold weightTableCartesianJet tablePartials
  rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  let tc := (weightPartialJet (dt := dt) (dx := dx) d i j).eval
    (.cons c (.cons (fun _ => t) (.cons (fun _ => x) .nil)))
  change (weightCartesianJet upper).eval
    (tc.append (.cons (ShiftEnclosure.vectorTensor y) (.cons (fun _ => P.L0) .nil))) = _
  have chartPartials := weightPartialJet_eval c i j d t x
  change tc = _ at chartPartials
  rw [chartPartials]
  exact weightCartesianJet_tableCell P d upper c i j y hL hy

end
end AlpogeBuckmaster.Translation.WeightEnclosure
