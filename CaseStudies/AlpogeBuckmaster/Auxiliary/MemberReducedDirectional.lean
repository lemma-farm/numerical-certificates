import Certificate.MemberReducedHess
import Translation.ReducedJetDirectional
import Translation.CartesianChartHess
import Translation.ProfileChart

namespace AlpogeBuckmaster.Translation.ProfileField

open NumericalCertificates RealNode Breakdown Breakdown.CertCell.GivenShape ShiftEnclosure
open ProfileKey (C3 radialChartMixed heightChartMixed)
open PressureShape (radialChartDirectional heightChartDirectional)
open ComplexNode.CoordinateEvaluation (sum_scalar)
open private reducedDirectional from Certificate.MemberReducedHess
open private entry from Certificate.ProfileKey

noncomputable section

/-- The member program reads its chart length and evaluates the six chart
slopes at the same Cartesian point and directions as the supplied chart jet. -/
theorem reducedDirectional_eval (f : TensorMap [Vec n,Vec k,R0,Vec 3] [C3,C3,C3,C3,C3,C3])
    (P : ShapeParams) (b : Tensor (Vec n)) (q : Tensor (Vec k)) (σ : ℝ) (y v w : Space)
    (hL : vectorEntry b 0 = P.chartLength)
    (u ut ux utt utx uxx : Tensor C3)
    (hf : f.eval (.cons b (.cons q (.cons (fun _ => σ) (.cons (vectorTensor y) .nil)))) =
      .cons u (.cons ut (.cons ux (.cons utt (.cons utx (.cons uxx .nil)))))) :
    let tv := radialChartDirectional P y v
    let xv := heightChartDirectional y v
    let tw := radialChartDirectional P y w
    let xw := heightChartDirectional y w
    let tvw := radialChartMixed P y v w
    let xvw := heightChartMixed y v w
    (reducedDirectional f).eval (.cons b (.cons q (.cons (fun _ => σ)
      (.cons (vectorTensor y) (.cons (vectorTensor v) (.cons (vectorTensor w) .nil)))))) =
      .cons u (.cons (fun a => (tv : ℂ)*ut a+(xv : ℂ)*ux a)
        (.cons (fun a => (tw : ℂ)*ut a+(xw : ℂ)*ux a)
          (.cons (fun a => ((tv*tw : ℝ):ℂ)*utt a+((tv*xw+xv*tw : ℝ):ℂ)*utx a+
            ((xv*xw : ℝ):ℂ)*uxx a+(tvw : ℂ)*ut a+(xvw : ℂ)*ux a) .nil))) := by
  intro tv xv tw xw tvw xvw
  let e : Tuple Tensor [Vec n,Vec k,R0,Vec 3,Vec 3,Vec 3] :=
    .cons b (.cons q (.cons (fun _ => σ) (.cons (vectorTensor y)
      (.cons (vectorTensor v) (.cons (vectorTensor w) .nil)))))
  let point : Tuple Tensor [Vec n,Vec k,R0,Vec 3] :=
    .cons b (.cons q (.cons (fun _ => σ) (.cons (vectorTensor y) .nil)))
  let L := (entry (.here : Slot [Vec n,Vec k,R0,Vec 3,Vec 3,Vec 3] _) 0).eval e
  let square := (normSq (.next (.next (.next .here)) : Slot [Vec n,Vec k,R0,Vec 3,Vec 3,Vec 3] _)).eval e
  let R : Tensor R0 := fun _ => ∑ a : Coord [], Real.sqrt (square a)
  have length : L = fun _ => P.chartLength := by
    funext a
    change (∑ i : Coord [n], ((if ((i 0).val : ℤ)-0=0 then 1 else 0 : ℤ) : ℝ)*b i) = _
    exact (sum_delta_vector b 0).trans hL
  have radius : R = fun _ => ‖y‖ := by
    funext a
    have hs (u : Coord []) : square u = ‖y‖^2 :=
      normSq_eval (.next (.next (.next .here))) e y (fun _ => rfl) u
    simp only [R, hs, Real.sqrt_sq (norm_nonneg y), sum_scalar]
  change (reducedDirectional f).eval e = _
  rw [reducedDirectional, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval,
    TensorMap.pipeMaps_eval, TensorMap.pipeMaps_eval]
  change ReducedJet.directional.eval ((f.eval point).append (ProfileKey.cartesianChartHess.eval
    (.cons (vectorTensor y) (.cons (vectorTensor v) (.cons (vectorTensor w) (.cons R (.cons L .nil))))))) = _
  rw [show f.eval point = _ from hf, length, radius, ProfileKey.cartesianChartHess_eval]
  exact ReducedJet.directional_eval u ut ux utt utx uxx tv xv tw xw tvw xvw

end
end AlpogeBuckmaster.Translation.ProfileField
