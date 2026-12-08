import Certificate.WeightDerivativeShareHat
import Translation.WeightDerivativeShare
import Translation.WeightDerivativeBoundMap
import Translation.WeightEnclosureScalarEvaluation

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode
open Breakdown Breakdown.CertCell Breakdown.CertCell.Instance
noncomputable section

theorem packedShareHatMap_eval (s : Layout width c e m) (b : BoundLayout width e m)
    (w : Tensor (CVec width)) (y : Space) (ι : Label)
    (hpos : 0 < (decodeWeights s w).chart.L0) :
    (packedShareHatMap s b).eval
      (.cons w (.cons (fun u => y (u 0)) (.cons (shareLabelTensor ι) .nil))) =
      .cons (fun _ => packedShareHat s w (decodeBoundValues b w (decodeWeights s w).chart).bounds ι y) .nil := by
  unfold packedShareHatMap
  apply packedShareMap_eval
  · intro i
    exact chartScalarInput_eval s.length (s.eps i).weight 1 w y (decodeWeights s w).chart rfl
  · intro i
    exact packedGradientBoundMap_eval s.length (s.eps i).weight 1 w (decodeWeights s w).chart y rfl hpos

theorem packedShareHatMap_sound (s : Layout width c e m) (b : BoundLayout width e m)
    (w : Tensor (CVec width)) (valid : IsWeightValues (decodeWeights s w))
    (ef : Fin e → ℝ) (mf : Fin m → ℝ) (es : Fin e → Space → ℝ) (ms : Fin m → Space → ℝ)
    (ι : Label) (y : Space) (o : Coord []) :
    ((decodeWeights s w).pieces ef mf es ms).shareHat
      (decodeBoundValues b w (decodeWeights s w).chart).bounds ι y ≤
      ((packedShareHatMap s b).eval
        (.cons w (.cons (fun u => y (u 0)) (.cons (shareLabelTensor ι) .nil)))).get .here o := by
  rw [packedShareHatMap_eval s b w y ι valid.chart_valid.L0_pos]
  exact packedShareHat_sound s w valid _ ef mf es ms ι y

end
end AlpogeBuckmaster.Translation.WeightEnclosure
