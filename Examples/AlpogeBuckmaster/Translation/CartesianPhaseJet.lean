import Translation.PressureEvaluationGeometry
import Translation.ProfileChart

namespace AlpogeBuckmaster.Translation.ProfileKey
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape PressureShape
open private plane unitPlane plane_ne_zero phase_factor space_ne_zero radialTimeCharacter from Translation.PressureEvaluation
open private unitPlaneDirectional timeDirectional from Translation.PressureEvaluationGeometry
noncomputable section

def angularDirectional (y v : Space) : ℝ :=
  (y 0 * v 1 - y 1 * v 0)/(y 0^2+y 1^2)


private theorem plane_re (y : Space) : (plane y).re = y 0 := by
  simp [plane,Complex.add_re,Complex.mul_re]

private theorem plane_im (y : Space) : (plane y).im = y 1 := by
  simp [plane,Complex.add_im,Complex.mul_im]

private theorem normalised_derivative (y v : Space) (hn : plane y ≠ 0) :
    unitPlaneDirectional y v = unitPlane y * Complex.I * (angularDirectional y v : ℂ) := by
  let z := plane y
  let d := plane v
  let r := ‖z‖
  let numer := y 0 * v 1 - y 1 * v 0
  have hsq : r^2 = y 0^2+y 1^2 := by
    rw [show r^2 = ‖z‖^2 from rfl,Complex.sq_norm,Complex.normSq_apply]
    dsimp only [z]
    rw [plane_re,plane_im]
    ring
  have rn : r ≠ 0 := norm_ne_zero_iff.mpr hn
  have rcn : (r : ℂ) ≠ 0 := by exact_mod_cast rn
  have hin : inner ℝ z d = v 0 * y 0 + v 1*y 1 := by
    rw [Complex.inner,Complex.mul_re]
    simp only [z,d,plane_re,plane_im,Complex.conj_re,Complex.conj_im]
    ring
  have mulIdentity : d*((r^2 : ℝ) : ℂ)-z*(inner ℝ z d : ℂ) =
      z*Complex.I*(numer : ℂ) := by
    apply Complex.ext <;>
      simp only [hsq,hin,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,sub_zero,add_zero,
        mul_zero,mul_one,z,d,plane_re,plane_im,numer] <;> ring
  change (d*(r:ℂ)-z*((inner ℝ z d / r : ℝ) : ℂ))/(r:ℂ)^2 =
    (z/(r:ℂ))*Complex.I * ((numer/(y 0^2+y 1^2) : ℝ) : ℂ)
  rw [← hsq]
  push_cast
  field_simp
  push_cast at mulIdentity
  linear_combination mulIdentity

/-- The angular phase derivative is periodic through the principal angle cut.
It uses the Cartesian azimuthal derivative and the scaled radial slope. -/
theorem phaseDirectional_cartesian (P : ShapeParams) (κ : FieldKey) (σ : ℝ) (y v : Space)
    (hL : 0 < P.chartLength) (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0) :
    phaseDirectional P κ σ y v = keyPhase P κ σ y * Complex.I *
      (↑((labelAzimuth P.azimuthOrder κ.label : ℤ) : ℝ) * (angularDirectional y v : ℂ) +
       ↑((κ.phaseIndex : ℝ)*phaseSlope P (chartCoord P y)*(inner ℝ y v/‖y‖^2))) := by
  have hn := plane_ne_zero offAxis
  have nz : (‖plane y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hn
  have hu : unitPlane y ≠ 0 := div_ne_zero hn nz
  let u := unitPlane y
  let m := labelAzimuth P.azimuthOrder κ.label
  have pow : u^(m-1)*u = u^m := by rw [← zpow_add_one₀ hu,Int.sub_add_cancel]
  have coeff : (κ.phaseIndex : ℝ)*phaseSlope P (chartCoord P y)*(inner ℝ y v/‖y‖^2) =
      (κ.phaseIndex : ℝ)*deriv P.radialPhase (‖y‖^2)*(2*inner ℝ y v) := by
    rw [phaseSlope,ProfileField.chartRadius_at_point P hL]
    field_simp [norm_ne_zero_iff.mpr (space_ne_zero offAxis)]
  rw [coeff,phase_factor P κ σ y hn]
  unfold phaseDirectional timeDirectional
  simp_rw [normalised_derivative y v hn]
  change (m : ℂ)*u^(m-1)*(u*Complex.I*(angularDirectional y v : ℂ)) *
    radialTimeCharacter P κ σ y + _ = _
  have angular : (m : ℂ)*u^(m-1)*(u*Complex.I*(angularDirectional y v : ℂ)) =
      (m : ℂ)*(u^(m-1)*u)*Complex.I*(angularDirectional y v : ℂ) := by ring
  rw [angular,pow]
  push_cast
  ring

end
end AlpogeBuckmaster.Translation.ProfileKey
