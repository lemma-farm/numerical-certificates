import Translation.CoefficientEnclosureDerivativeSigns
import Translation.WeightDerivativeOriginEvaluation

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open Breakdown Breakdown.CertCell Breakdown.CertCell.Instance
open NumericalCertificates ComplexNode
noncomputable section

/-- The convection share with its epsilon gradient norms replaced by
the packed derivative upper bounds. -/
def packedShareHat (s : Layout width c e m) (w : Tensor (CVec width))
    (h : HarmonicBounds) (ι : ℤ × ℤ) (y : Space) : ℝ :=
  let W := decodeWeights s w
  ∑ i : Fin e,
    let a := W.eps i
    let v := (packedSelectedCell W.chart (s.eps i).weight w 1 y).value y
    let g := packedGradientBound W.chart (s.eps i).weight w 1 y
    a.share1.eval W.chart y * ModeWeights.ind (PieceWeights.inPiece a.modes ι) *
      ModeWeights.ind (0 < v + g) +
      a.share2.eval W.chart y * ModeWeights.ind (0 < v) *
      PieceWeights.outward h a.modes h.ampW ι y / a.scale.eval W.chart y

private theorem indicator_nonneg (P : Prop) : 0 ≤ ModeWeights.ind P := by
  unfold ModeWeights.ind
  split <;> norm_num

theorem packedShareHat_sound (s : Layout width c e m) (w : Tensor (CVec width))
    (valid : IsWeightValues (decodeWeights s w)) (h : HarmonicBounds)
    (ef : Fin e → ℝ) (mf : Fin m → ℝ) (es : Fin e → Space → ℝ) (ms : Fin m → Space → ℝ)
    (ι : ℤ × ℤ) (y : Space) :
    ((decodeWeights s w).pieces ef mf es ms).shareHat h ι y ≤ packedShareHat s w h ι y := by
  let W := decodeWeights s w
  have hL := valid.chart_valid.L0_pos
  unfold PieceWeights.shareHat packedShareHat
  apply Finset.sum_le_sum
  intro i _
  rw [packedSelectedCell_eval]
  apply add_le_add_left
  have gradient := packedGradientBound_sound W.chart (s.eps i).weight w 1 y hL
    (valid.eps_joined i) (valid.eps_flat i)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg
    (CoefficientEnclosure.stepDatum_nonneg W.chart hL _ (valid.eps_steps i).1 y) (indicator_nonneg _))
  have order := add_le_add_right gradient (((decodeWeights s w).eps i).weight.eval W.chart y)
  exact (show ModeWeights.ind (0 < (((decodeWeights s w).eps i).weight.eval W.chart y) +
      ‖fderiv ℝ ((decodeScalar (s.eps i).weight 1 w).eval W.chart) y‖) ≤
    ModeWeights.ind (0 < (((decodeWeights s w).eps i).weight.eval W.chart y) +
      packedGradientBound W.chart (s.eps i).weight w 1 y) from by
    unfold ModeWeights.ind
    split
    · rename_i pos
      simp [pos.trans_le order]
    · split <;> norm_num)

end
end AlpogeBuckmaster.Translation.WeightEnclosure
