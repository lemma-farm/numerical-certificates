import Translation.OrbitEvaluationField

namespace AlpogeBuckmaster.Translation.ProfileTime
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellCert.GivenFields (heightRatio radialVec polarVecQ azimVecQ)
noncomputable section

def frequency (m : ℤ) : ℝ := 2*Real.pi*(m : ℝ)

def phaseShift (m : ℤ) : ℝ := 1/(4*(m : ℝ))

private theorem keyVector_shift (P : ShapeParams) (κ : FieldKey) (A : KeyAmp)
    (σ : ℝ) (y : Space) (i : Fin 3) (nz : labelTime κ.label ≠ 0) :
    keyVector P κ A (σ + phaseShift (labelTime κ.label)) y i =
      Complex.I * keyVector P κ A σ y i := by
  let m := labelTime κ.label
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast nz
  let a := (labelAzimuth P.azimuthOrder κ.label : ℝ)*pointAngle y
  let b := (κ.phaseIndex : ℝ)*P.radialPhase (‖y‖ ^ 2)
  have eq : frequency m * (σ+phaseShift m) + a + b = frequency m * σ + a + b + Real.pi/2 := by
    unfold frequency phaseShift
    field_simp
    ring
  unfold keyVector keyPhase
  change Complex.exp ((↑(frequency m * (σ+phaseShift m) + a + b) : ℂ) * Complex.I) * _ =
    Complex.I * (Complex.exp ((↑(frequency m * σ + a + b) : ℂ) * Complex.I) * _)
  rw [eq, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I]
  ring

/-- Valid at every position, since only time varies and the geometric
amplitudes are fixed. -/
theorem keyVector_hasDerivAt (P : ShapeParams) (κ : FieldKey) (A : KeyAmp) (σ : ℝ) (y : Space) (i : Fin 3) :
    HasDerivAt (fun s => keyVector P κ A s y i)
      ((frequency (labelTime κ.label) : ℂ) * keyVector P κ A (σ+phaseShift (labelTime κ.label)) y i) σ := by
  let m := labelTime κ.label
  let a := (labelAzimuth P.azimuthOrder κ.label : ℝ)*pointAngle y
  let b := (κ.phaseIndex : ℝ)*P.radialPhase (‖y‖ ^ 2)
  let amp := reducedComps P κ A (chartCoord P y) (heightRatio y) 0 * (radialVec y i : ℂ) +
    reducedComps P κ A (chartCoord P y) (heightRatio y) 1 * (polarVecQ y i : ℂ) +
    reducedComps P κ A (chartCoord P y) (heightRatio y) 2 * (azimVecQ y i : ℂ)
  have h : HasDerivAt (fun s : ℝ => frequency m*s+a+b) (frequency m) σ := by
    simpa using (((hasDerivAt_id σ).const_mul (frequency m)).add_const a).add_const b
  have h' := ((h.ofReal_comp.mul_const Complex.I).cexp).mul_const amp
  have dc : HasDerivAt (fun s => keyVector P κ A s y i)
      (Complex.exp ((↑(frequency m*σ+a+b) : ℂ) * Complex.I) *
        ((frequency m : ℂ)*Complex.I) * amp) σ := h'
  convert dc using 1
  by_cases zero : m = 0
  · simp [m, zero, frequency]
  · rw [keyVector_shift P κ A σ y i zero]
    change (frequency m : ℂ) * (Complex.I *
      (Complex.exp ((↑(frequency m*σ+a+b) : ℂ) * Complex.I) * amp)) = _
    ring

theorem keyVector_re_hasDerivAt (P : ShapeParams) (κ : FieldKey) (A : KeyAmp)
    (σ : ℝ) (y : Space) (i : Fin 3) :
    HasDerivAt (fun s => (keyVector P κ A s y i).re)
      (frequency (labelTime κ.label) * (keyVector P κ A (σ+phaseShift (labelTime κ.label)) y i).re) σ := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt σ (keyVector_hasDerivAt P κ A σ y i)
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] using! h

end
end AlpogeBuckmaster.Translation.ProfileTime
