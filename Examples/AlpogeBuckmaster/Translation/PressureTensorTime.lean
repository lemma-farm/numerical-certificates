import Translation.PressureEvaluationTables

namespace AlpogeBuckmaster.Translation.PressureShape
open NumericalCertificates RealNode
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open private weightAt from Translation.PressureEvaluation
open private injective_key from Translation.PressureShape
noncomputable section

/-- Time differentiates only the exponential phase of a pressure key. -/
def keyTime (P : ShapeParams) (κ : FieldKey) (A : PressureKeyAmp) (σ : ℝ) (y : Space) : ℂ :=
  keyPhase P κ σ y * ((2*Real.pi*(labelTime κ.label : ℝ) : ℝ) : ℂ) * Complex.I *
    (weightAt P A y * A.amp.evalHalf (chartCoord P y) (Breakdown.CellCert.GivenFields.heightRatio y))

theorem keyTime_hasDerivAt (P : ShapeParams) (κ : FieldKey) (A : PressureKeyAmp) (σ : ℝ) (y : Space) :
    HasDerivAt (fun τ => pressureKeyValue P κ A τ y) (keyTime P κ A σ y) σ := by
  let b : ℝ := 2*Real.pi*(labelTime κ.label : ℝ)
  let c : ℝ := (labelAzimuth P.azimuthOrder κ.label : ℝ) * pointAngle y
  let d : ℝ := (κ.phaseIndex : ℝ) * P.radialPhase (‖y‖^2)
  have h : HasDerivAt (fun τ : ℝ => b*τ+c+d) b σ := by
    simpa [mul_one] using ((((hasDerivAt_id σ).const_mul b).add_const c).add_const d)
  have e := (h.ofReal_comp.mul_const Complex.I).cexp
  convert e.mul_const (weightAt P A y * A.amp.evalHalf (chartCoord P y)
    (Breakdown.CellCert.GivenFields.heightRatio y)) using 1
  · rfl
  · change keyPhase P κ σ y * (b : ℂ) * Complex.I * _ =
      keyPhase P κ σ y * ((b : ℂ) * Complex.I) * _
    rw [mul_assoc _ _ Complex.I]

def fieldTime (f : FieldLayout) (off : ℕ) (w : Tensor (Vec n)) (P : ShapeParams) (σ : ℝ)
    (y : Space) : ℝ :=
  ∑ j : Fin f.count, (keyTime P (f.key j).paperKey (amplitudeAt f off w j) σ y).re

theorem fieldTime_hasDerivAt (f : FieldLayout) (off : ℕ) (w : Tensor (Vec n)) (P : ShapeParams)
    (σ : ℝ) (y : Space) :
    HasDerivAt (fun τ => shapePressure P (fieldData f off w) τ y) (fieldTime f off w P σ y) σ := by
  have h (j : Fin f.count) : HasDerivAt (fun τ =>
      (pressureKeyValue P (f.key j).paperKey (amplitudeAt f off w j) τ y).re)
      (keyTime P (f.key j).paperKey (amplitudeAt f off w j) σ y).re σ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt σ (keyTime_hasDerivAt P _ _ σ y)
  convert HasDerivAt.fun_sum (u := Finset.univ) fun j _ => h j using 1
  · funext τ
    unfold shapePressure
    change (∑ κ ∈ keySet f, pressureKeyValue P κ ((fieldData f off w).amp κ) τ y).re = _
    rw [keySet,Finset.sum_image (fun _ _ _ _ e => injective_key f e),Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [fieldData_amplitude]
  · rfl

theorem pressureTime_hasDerivAt (s : Layout k) (w : Tensor (Data s)) (R : ProfileShapeEntry k)
    (q : Fin k → ℝ) (σ : ℝ) (y : Space) :
    HasDerivAt (fun τ => (decode s w).pressure R q τ y)
      (fieldTime (s.field 0) (s.offset 0) w (R.paramsAt q) σ y +
        ∑ i : Fin k, q i * fieldTime (s.field i.succ) (s.offset i.succ) w (R.paramsAt q) σ y) σ := by
  let P := R.paramsAt q
  have h (i : Fin (k+1)) := fieldTime_hasDerivAt (s.field i) (s.offset i) w P σ y
  exact (h 0).add (HasDerivAt.fun_sum fun i _ => (h i.succ).const_mul (q i))

end
end AlpogeBuckmaster.Translation.PressureShape
