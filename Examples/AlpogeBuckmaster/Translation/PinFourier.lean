import PaperDefinitions
import Translation.PinFourierProject
import Translation.PinFourierGeometry

namespace AlpogeBuckmaster.Translation.PinFourier
open Breakdown Breakdown.CertCell Breakdown.CoerciveWeak
open Breakdown.CellCert.CellAnalysis (CellBox cylPoint)
open FourierReference
open Classical
open private sum_coord from Translation.DefectFieldsCoordinates
noncomputable section

def containing (box : Fin count → CellBox) (p : ℝ × ℝ) : Finset (Fin count) :=
  Finset.univ.filter (fun K => (p.1, |p.2|) ∈ (box K).rect)

abbrev Entry (count : ℕ) := (Σ _ : Fin count, Harmonic)
abbrev SpinIndex := Fin 3 × Fin 3 × Fin 3 × Fin 3

def entries (F : CellMatField count) (box : Fin count → CellBox) (p : ℝ × ℝ) :
    Finset (Entry count) :=
  (containing box p).sigma F.labels

def spin (s : Fin 3) : ℤ := (s.val : ℤ) - 1

/-- The three Fourier coefficients of the corotated frame on the axis.
Rows label the output Cartesian component, columns the frame direction. -/
def frameSpin (s i a : Fin 3) : ℂ :=
  let c : ℂ := if s = 1 then 0 else 1 / 2
  let t : ℂ := if s = 0 then Complex.I / 2 else if s = 2 then -Complex.I / 2 else 0
  (!![c, t, 0; -t, c, 0; 0, 0, if s = 1 then 1 else 0] : Matrix (Fin 3) (Fin 3) ℂ) a i

theorem frameSpin_exp (φ : ℝ) (i a : Fin 3) :
    (frameUnit (-φ) i a : ℂ) = ∑ s : Fin 3, cis ((spin s : ℝ) * φ) * frameSpin s i a := by
  have plus : cis φ = ((Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ) * Complex.I := by
    simp [cis, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have minus : cis (-φ) = ((Real.cos φ : ℝ) : ℂ) - ((Real.sin φ : ℝ) : ℂ) * Complex.I := by
    rw [cis_neg, plus]
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
      mul_neg, sub_eq_add_neg]
  rw [Fin.sum_univ_three, frame_coord]
  fin_cases i <;> fin_cases a <;>
    norm_num [frameSpin, spin, plus, minus, show cis 0 = 1 by simp [cis]] <;> ring_nf <;>
    simp [Complex.I_sq]

def halfProject (ξ η : Harmonic) (c : ℂ) : ℂ :=
  (if ξ = η then c / 2 else 0) + (if ξ = -η then starRingEnd ℂ c / 2 else 0)

def offAxisAmp (F : CellMatField count) (box : Fin count → CellBox) (p : ℝ × ℝ)
    (a b : Fin 3) (e : Entry count) : ℂ :=
  F.planeValue box e.1 e.2 a b p

def axisHarmonic (e : Entry count × SpinIndex) : Harmonic :=
  (labelTime e.1.2, spin e.2.2.2.1 + spin e.2.2.2.2)

def axisAmp (F : CellMatField count) (box : Fin count → CellBox) (p : ℝ × ℝ)
    (a b : Fin 3) (e : Entry count × SpinIndex) : ℂ :=
  F.planeValue box e.1.1 e.1.2 e.2.1 e.2.2.1 p *
    frameSpin e.2.2.2.1 e.2.1 a * frameSpin e.2.2.2.2 e.2.2.1 b

/-- Exact Fourier coefficient on the nonnegative radial half-plane. Every
closed contributing solid is retained. On the axis each of the two rotated
frame factors contributes an angular shift in `{-1,0,1}`. -/
def cellCoefficient (F : CellMatField count) (box : Fin count → CellBox) (m : ℕ)
    (ι : Harmonic) (p : ℝ × ℝ) (a b : Fin 3) : ℂ :=
  let ξ := labelHarmonic m ι
  if p.1 = 0 then
    ∑ e ∈ entries F box p ×ˢ (Finset.univ : Finset SpinIndex), halfProject ξ (axisHarmonic e) (axisAmp F box p a b e)
  else
    ∑ e ∈ entries F box p, halfProject ξ (labelHarmonic m e.2) (offAxisAmp F box p a b e)

private def sampled (F : CellMatField count) (box : Fin count → CellBox) (m : ℕ)
    (p : ℝ × ℝ) (a b : Fin 3) (τ φ : ℝ) (_ : Unit) : ℝ :=
  axialRot (-φ) (F.field box m τ (axialRot φ (planePoint p)) (axialRot φ (unitVector b))) a

private theorem samples_frame (F : CellMatField count) (box : Fin count → CellBox) (m : ℕ)
    (p : ℝ × ℝ) (hr : 0 ≤ p.1) (a b : Fin 3) (τ φ : ℝ) :
    sampled F box m p a b τ φ () =
      ∑ e ∈ entries F box p, ∑ i : Fin 3, ∑ j : Fin 3,
        (labelPhase m e.2 τ (pointAngle (cylPoint p.1 φ p.2)) * F.planeValue box e.1 e.2 i j p).re *
          frameUnit (pointAngle (cylPoint p.1 φ p.2) - φ) i a *
          frameUnit (pointAngle (cylPoint p.1 φ p.2) - φ) j b := by
  let y := cylPoint p.1 φ p.2
  unfold sampled CellMatField.field
  rw [axialRot_planePoint]
  change axialRot (-φ)
    ((∑ K, (box K).solid.indicator (fun y =>
      ∑ l ∈ F.labels K, CellMatField.frameMap (pointAngle y)
        (fun i j => (labelPhase m l τ (pointAngle y) * F.planeValue box K l i j (pointPlane y)).re)) y)
        (axialRot φ (unitVector b))) a = _
  rw [entries, Finset.sum_sigma, containing, Finset.sum_filter]
  simp only [sum_apply, rotation_sum, sum_coord]
  apply Finset.sum_congr rfl
  intro K _
  by_cases h : (p.1, |p.2|) ∈ (box K).rect
  · rw [ite_eq_left h, Set.indicator_of_mem ((mem_solid_cyl (box K) p φ hr).2 h)]
    simp only [sum_apply, rotation_sum, sum_coord, frame_corotate,
      show pointPlane y = p from pointPlane_cyl p φ hr, y]
  · rw [ite_eq_right h, Set.indicator_of_notMem (fun H => h ((mem_solid_cyl (box K) p φ hr).1 H))]
    simp only [zero_apply]
    fin_cases a <;> simp [rotation_zero, rotation_one, rotation_two]

private theorem frame_zero (i a : Fin 3) :
    frameUnit 0 i a = if i = a then 1 else 0 := by
  fin_cases i <;> fin_cases a <;> norm_num [frame_coord]

private theorem samples_off_axis (F : CellMatField count) (box : Fin count → CellBox) (m : ℕ)
    (p : ℝ × ℝ) (hr : 0 < p.1) (a b : Fin 3) (τ φ : ℝ) :
    sampled F box m p a b τ φ () =
      ∑ e ∈ entries F box p, (wave (labelHarmonic m e.2) τ φ * offAxisAmp F box p a b e).re := by
  rw [samples_frame F box m p hr.le]
  simp_rw [angle_frame_sub _ _ _ hr, phase_angle m _ _ _ _ _ hr, frame_zero]
  apply Finset.sum_congr rfl
  intro e _
  simp [offAxisAmp, mul_ite, wave, labelPhase, labelHarmonic]

private theorem wave_spin (s : Fin 3) (τ φ : ℝ) : cis ((spin s : ℝ) * φ) = wave (0, spin s) τ φ := by
  simp [wave, cis]

private theorem samples_axis_entry (F : CellMatField count) (box : Fin count → CellBox) (m : ℕ)
    (p : ℝ × ℝ) (a b i j : Fin 3) (τ φ : ℝ) (e : Entry count) :
    (labelPhase m e.2 τ 0 * F.planeValue box e.1 e.2 i j p).re *
       frameUnit (-φ) i a * frameUnit (-φ) j b =
    ∑ s : Fin 3, ∑ t : Fin 3,
      (wave (axisHarmonic (e,i,j,s,t)) τ φ * axisAmp F box p a b (e,i,j,s,t)).re := by
  let v := F.planeValue box e.1 e.2 i j p
  have time : labelPhase m e.2 τ 0 = wave (labelTime e.2, 0) τ φ := by simp [labelPhase, wave]
  calc
    _ = ((wave (labelTime e.2, 0) τ φ * v) * (frameUnit (-φ) i a : ℂ) *
          (frameUnit (-φ) j b : ℂ)).re := by
      simp [time, v, Complex.mul_re]
    _ = _ := by
      rw [frameSpin_exp, frameSpin_exp]
      simp only [Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
      conv_lhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      congr 1
      have freq : ((labelTime e.2, 0) : Harmonic) + (0,spin s) + (0,spin t) =
          axisHarmonic (e,i,j,s,t) := by simp [axisHarmonic]
      rw [← freq, wave_add, wave_add, ← wave_spin s τ φ, ← wave_spin t τ φ]
      unfold axisAmp v
      ring

private theorem samples_axis (F : CellMatField count) (box : Fin count → CellBox) (m : ℕ)
    (p : ℝ × ℝ) (hr : p.1 = 0) (a b : Fin 3) (τ φ : ℝ) :
    sampled F box m p a b τ φ () =
      ∑ e ∈ entries F box p ×ˢ (Finset.univ : Finset SpinIndex),
        (wave (axisHarmonic e) τ φ * axisAmp F box p a b e).re := by
  rw [samples_frame F box m p hr.ge]
  have angle : pointAngle (cylPoint p.1 φ p.2) = 0 := hr ▸ angle_zero_radius φ p.2
  simp only [angle, zero_sub, Finset.sum_product, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact samples_axis_entry F box m p a b i j τ φ e

theorem labelGrad_eq (F : CellMatField count) (box : Fin count → CellBox) (m : ℕ)
    (ι : Harmonic) (p : ℝ × ℝ) (hr : 0 ≤ p.1) (a b : Fin 3) :
    labelGrad m ι (F.field box m) p (a,b) = cellCoefficient F box m ι p a b := by
  change modeAverage (labelHarmonic m ι) (fun τ φ (_ : Unit) =>
    axialRot (-φ) (F.field box m (0 + τ) (axialRot φ (planePoint p)) (axialRot φ (unitVector b))) a) () = _
  simp only [zero_add]
  change modeAverage (labelHarmonic m ι) (sampled F box m p a b) () = _
  by_cases axis : p.1 = 0
  · rw [cellCoefficient, ite_eq_left axis]
    exact projectsWaves (Entry count × SpinIndex) Unit
      (entries F box p ×ˢ (Finset.univ : Finset SpinIndex)) axisHarmonic
      (axisAmp F box p a b) (sampled F box m p a b) ()
      (samples_axis F box m p axis a b) (labelHarmonic m ι)
  · rw [cellCoefficient, ite_eq_right axis]
    exact projectsWaves (Entry count) Unit (entries F box p)
      (fun e => labelHarmonic m e.2) (offAxisAmp F box p a b) (sampled F box m p a b) ()
      (samples_off_axis F box m p (lt_of_le_of_ne hr (Ne.symm axis)) a b) (labelHarmonic m ι)

/-- The installed pin uses the finite formula at every point of a closed cell. -/
theorem gradAt_eq {D : CellLayerData k C nE nM} (inst : Instance.IsPinInstance D)
    (K : Fin D.mesh.count) (i : Fin k) (ι : Harmonic) (p : ℝ × ℝ)
    (hp : p ∈ (D.mesh.box K).rect) (a b : Fin 3) :
    CellCalculus.gradAt D.azimuthOrder ι (D.cert.pin i) a b p =
      cellCoefficient (D.pinValues i) D.mesh.box D.azimuthOrder ι p a b := by
  rw [inst.pin_eq]
  exact labelGrad_eq _ _ _ _ _ ((inst.mesh_valid.box_valid K).r_order.1.trans hp.1.1) _ _

end
end AlpogeBuckmaster.Translation.PinFourier
