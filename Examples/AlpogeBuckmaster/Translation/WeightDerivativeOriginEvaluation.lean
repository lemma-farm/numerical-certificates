import Translation.WeightDerivativeReplay
import Translation.WeightDerivativeBoundaryOrigin
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open Breakdown Breakdown.CellCert.GivenFields Breakdown.CertCell.Instance
open NumericalCertificates RealNode ComplexNode
open private line from Translation.WeightDerivativeJet
noncomputable section

private theorem unit_norm (i : Fin 3) : ‖unitVector i‖ = 1 := by simp [unitVector]

private theorem unit_coord (i j : Fin 3) : unitVector i j = if i = j then 1 else 0 := by
  simp [unitVector,PiLp.single_apply,eq_comm]

private theorem radialSlice_deriv (s : ScalarBlock width) (w : Tensor (CVec width))
    (decay : ℕ) (upper : Bool) (i j : ℕ) (x : ℝ) :
    deriv (scalarRadialSlice (decodeScalar s decay w) upper i j x) 0 =
      (packedRadialSlice s w decay upper i j x).first 0 (unitVector 0) := by
  have d := (packedRadialSlice_sound s w decay upper i j x).first 0
    (Set.mem_univ _) (unitVector 0)
  have val (t : ℝ) :
      (packedRadialSlice s w decay upper i j x).value (line 0 (unitVector 0) t) =
        scalarRadialSlice (decodeScalar s decay w) upper i j x t := by
    rw [packedRadialSlice_value]
    have h : line 0 (unitVector 0) t 0 = t := by
      simp [line,PiLp.smul_apply,unit_coord]
    simp only [scalarRadialSlice,h]
    rfl
  simp_rw [val] at d
  exact d.deriv

/-- Evaluate the upper vertical slope at the radial origin of the packed
epsilon or mu weight. If the Fréchet derivative exists, horizontal symmetry
kills the other two components. If it does not exist the paper uses zero. -/
def packedOriginGradientBound (P : ChartParams) (s : ScalarBlock width) (w : Tensor (CVec width))
    (decay : ℕ) : ℝ :=
  let S := decodeScalar s decay w
  let j := cellIndex S.upper.mesh.xBreaks 1
  |(packedRadialSlice s w decay true 0 j 1).first 0 (unitVector 0) / P.L0|

theorem packedOriginGradientBound_sound (P : ChartParams) (s : ScalarBlock width)
    (w : Tensor (CVec width)) (decay : ℕ) (hL : 0 < P.L0)
    (hS : IsJoinedScalar n (decodeScalar s decay w)) (flat : IsFlatAtOrigin (decodeScalar s decay w)) :
    ‖fderiv ℝ ((decodeScalar s decay w).eval P) 0‖ ≤ packedOriginGradientBound P s w decay := by
  let S := decodeScalar s decay w
  let L := fderiv ℝ (S.eval P) 0
  by_cases hf : DifferentiableAt ℝ (S.eval P) 0
  · have horizontal (i : Fin 3) (hi : i ≠ 2) : L (unitVector i) = 0 := by
      let v := unitVector i
      have hp := scalarEval_origin_fderiv_apply hL hS flat hf v
      have hm := scalarEval_origin_fderiv_apply hL hS flat hf (-v)
      have hz : v 2 = 0 := by simp [v,unit_coord,hi]
      have same : L v = L (-v) := by
        change fderiv ℝ (S.eval P) 0 v = fderiv ℝ (S.eval P) 0 (-v)
        simp only [selectedHalf,selectedHeight,heightJet_value,upperSide,heightRatio,PiLp.neg_apply,
          hz,neg_zero,zero_div,le_refl,decide_true,ite_true,norm_neg] at hp hm
        exact hp.trans hm.symm
      rw [map_neg] at same
      linarith
    have up : L (unitVector 2) = (packedRadialSlice s w decay true 0
        (cellIndex S.upper.mesh.xBreaks 1) 1).first 0 (unitVector 0) / P.L0 := by
      have h := scalarEval_origin_fderiv_apply hL hS flat hf (unitVector 2)
      change fderiv ℝ (S.eval P) 0 (unitVector 2) = _
      simp only [selectedHalf,selectedHeight,heightJet_value,upperSide,heightRatio,unit_coord,
        unit_norm,ite_true,zero_le_one,decide_true,div_self one_ne_zero] at h
      rw [radialSlice_deriv] at h
      simpa only [div_eq_mul_inv,one_mul] using h
    change ‖L‖ ≤ _
    rw [norm_clm_eq_cartesian,Fin.sum_univ_three,horizontal 0 (by decide),horizontal 1 (by decide)]
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,Real.sqrt_sq_eq_abs]
    exact le_of_eq (congrArg abs up)
  · rw [fderiv_zero_of_not_differentiableAt hf,norm_zero]
    exact abs_nonneg _

/-- A finite bound at every Cartesian query, with a separate first-row
calculation at the radial origin. -/
def packedGradientBound (P : ChartParams) (s : ScalarBlock width) (w : Tensor (CVec width))
    (decay : ℕ) (y : Space) : ℝ :=
  if y = 0 then packedOriginGradientBound P s w decay
  else packedBranchMaximum P s w decay y (fun J => jetGradientNorm J y)

theorem packedGradientBound_sound (P : ChartParams) (s : ScalarBlock width)
    (w : Tensor (CVec width)) (decay : ℕ) (y : Space) (hL : 0 < P.L0)
    (hS : IsJoinedScalar n (decodeScalar s decay w)) (flat : IsFlatAtOrigin (decodeScalar s decay w)) :
    ‖fderiv ℝ ((decodeScalar s decay w).eval P) y‖ ≤ packedGradientBound P s w decay y := by
  by_cases hy : y = 0
  · subst y
    simp only [packedGradientBound,ite_true]
    exact packedOriginGradientBound_sound P s w decay hL hS flat
  · rw [packedGradientBound,ite_eq_right hy]
    exact packedGradientBound_nonzero P s w decay y hL hy hS

end
end AlpogeBuckmaster.Translation.WeightEnclosure
