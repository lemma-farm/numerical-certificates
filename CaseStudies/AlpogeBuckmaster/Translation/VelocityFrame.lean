import Translation.CartesianPhaseJet

namespace AlpogeBuckmaster.Translation.VelocityChart
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellCert.GivenFields (heightRatio qOf radialVec polarVecQ azimVecQ)
open private line alongLine from Translation.PressureEvaluationDifferential
open private radiusLine coordinateLine line_zero from Translation.PressureEvaluationGeometry
noncomputable section

def frame (y : Space) (i j : Fin 3) : ℝ :=
  ![radialVec y i, polarVecQ y i, azimVecQ y i] j

def radialDirectional (y v : Space) (i : Fin 3) : ℝ :=
  (v i * ‖y‖ - y i * (inner ℝ y v / ‖y‖)) / ‖y‖^2

def frameDirectional (y v : Space) (i j : Fin 3) : ℝ :=
  let a := radialVec y
  let da := radialDirectional y v
  ![da i,
    ![da 2*a 0+a 2*da 0, da 2*a 1+a 2*da 1, 2*a 2*da 2] i,
    ![-da 1, da 0, 0] i] j

private theorem polarVecQ_eq (y : Space) (i : Fin 3) :
    polarVecQ y i = ![radialVec y 2 * radialVec y 0, radialVec y 2 * radialVec y 1,
      radialVec y 2 ^ 2 - 1] i := by
  fin_cases i <;> simp [polarVecQ, heightRatio, qOf, radialVec] <;> ring

private theorem azimVecQ_eq (y : Space) (i : Fin 3) :
    azimVecQ y i = ![-radialVec y 1, radialVec y 0, 0] i := by
  fin_cases i <;> simp [azimVecQ, radialVec, neg_div]

private theorem radial_line (y v : Space) (hy : y ≠ 0) (i : Fin 3) :
    HasDerivAt (fun a => radialVec (line y v a) i) (radialDirectional y v i) 0 := by
  have dn : ‖line y v 0‖ ≠ 0 := by rw [line_zero]; exact norm_ne_zero_iff.mpr hy
  have h := (coordinateLine y v i).div (radiusLine y v hy) dn
  simpa only [radialVec, radialDirectional, line_zero, mul_comm] using! h

private theorem frame_line (y v : Space) (hy : y ≠ 0) (i j : Fin 3) :
    HasDerivAt (fun a => frame (line y v a) i j) (frameDirectional y v i j) 0 := by
  have R := radial_line y v hy
  fin_cases j
  · exact R i
  · fin_cases i
    · simpa [frame, frameDirectional, polarVecQ_eq, line_zero] using! (R 2).mul (R 0)
    · simpa [frame, frameDirectional, polarVecQ_eq, line_zero] using! (R 2).mul (R 1)
    · simpa [frame, frameDirectional, polarVecQ_eq, line_zero] using! ((R 2).fun_pow 2).sub_const 1
  · fin_cases i
    · simpa [frame, frameDirectional, azimVecQ_eq] using! (R 1).neg
    · simpa [frame, frameDirectional, azimVecQ_eq] using! R 0
    · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)

theorem frame_differentiableAt (y : Space) (hy : y ≠ 0) (i j : Fin 3) :
    DifferentiableAt ℝ (fun z => frame z i j) y := by
  have hn : DifferentiableAt ℝ (fun z : Space => ‖z‖) y :=
    (contDiffAt_norm ℝ (n := 1) hy).differentiableAt one_ne_zero
  have R (i : Fin 3) : DifferentiableAt ℝ (fun z => radialVec z i) y := by
    have hi : DifferentiableAt ℝ (fun z : Space => z i) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
    have hiN := (differentiableAt_inv (norm_ne_zero_iff.mpr hy)).comp y hn
    simpa only [radialVec, div_eq_mul_inv] using! hi.fun_mul hiN
  fin_cases j
  · exact R i
  · fin_cases i
    · simpa [frame, polarVecQ_eq] using! (R 2).fun_mul (R 0)
    · simpa [frame, polarVecQ_eq] using! (R 2).fun_mul (R 1)
    · simpa [frame, polarVecQ_eq] using ((R 2).pow 2).sub_const 1
  · fin_cases i
    · simpa [frame, azimVecQ_eq] using (R 1).neg
    · simpa [frame, azimVecQ_eq] using R 0
    · exact differentiableAt_const _

/-- The Cartesian derivative of the frame used by the key vector, including
its factor of the squared sine in the polar component. -/
theorem fderiv_frame_apply (y v : Space) (hy : y ≠ 0) (i j : Fin 3) :
    fderiv ℝ (fun z => frame z i j) y v = frameDirectional y v i j :=
  (alongLine (frame_differentiableAt y hy i j) v).unique (frame_line y v hy i j)

end
end AlpogeBuckmaster.Translation.VelocityChart
