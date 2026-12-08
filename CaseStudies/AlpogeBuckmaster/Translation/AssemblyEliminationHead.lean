import Translation.TreeGaugeMoments

namespace AlpogeBuckmaster.Translation.AssemblyElimination
open Breakdown.CertCell Assembly CellCalculus
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open Breakdown.CellCert.CellCoordinates MeshSkeletonInternal
open MeasureTheory TreeGauge
noncomputable section

private theorem constant_mode (m : ℕ) (n : ℤ) (r z : ℝ) :
    presMode m n (fun _ => 1) r z = if n * m = 0 then 1 else 0 := by
  let a : ℤ := n * m
  have az : azimuth m n = (a : ℝ) := by simp [azimuth, a]
  unfold presMode
  rw [az]
  change _ = if a = 0 then 1 else 0
  simp only [Complex.ofReal_one, mul_one]
  split_ifs with ha
  · simp [ha, intervalIntegral.integral_const, Complex.real_smul]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  · let c : ℂ := (-(a : ℂ)) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast ha)) Complex.I_ne_zero
    have integrand (θ : ℝ) : Complex.exp ((-( (a : ℝ) * θ) : ℝ) * Complex.I) =
        Complex.exp (c * (θ : ℂ)) := by
      congr 1
      push_cast
      unfold c
      ring
    have endpoint : c * ((2 * Real.pi : ℝ) : ℂ) = ((-a : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      unfold c
      push_cast
      ring
    have intZero : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp ((-((a : ℝ) * θ) : ℝ) * Complex.I)) = 0 := by
      simp_rw [integrand]
      rw [integral_exp_mul_complex hc, endpoint, Complex.exp_int_mul_two_pi_mul_I]
      simp
    change _ * (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((-((a : ℝ) * θ) : ℝ) * Complex.I)) = 0
    rw [intZero, mul_zero]

private theorem width_cancel {c o : ℝ} (hne : o ≠ c) :
    edgeSign c o * (((1 / (c-o) : ℝ)) : ℂ) * ((volume : Measure ℝ).real (Set.Icc (min c o) (max c o)) : ℂ) = 1 := by
  rw [Real.volume_real_Icc_of_le (min_le_max)]
  have hz : (c : ℂ) - (o : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hne.symm)
  rcases lt_or_gt_of_ne hne with h|h
  · simp only [edgeSign, ite_eq_left h, max_eq_left h.le, min_eq_right h.le,
      Complex.ofReal_sub, one_div, one_mul]
    rw [Complex.ofReal_inv, Complex.ofReal_sub]
    exact inv_mul_cancel₀ hz
  · simp only [edgeSign, ite_eq_right h.not_gt, max_eq_right h.le, min_eq_left h.le,
      Complex.ofReal_inv, Complex.ofReal_sub, one_div]
    calc
      _ = ((c : ℂ) - (o : ℂ))⁻¹ * ((c : ℂ) - (o : ℂ)) := by ring
      _ = 1 := inv_mul_cancel₀ hz

private theorem constant_face (S : FaceSegment) (valid : IsFaceSegment S) (d : ℕ) :
    S.moment true (fun _ => 1) (fun _ => 0) (fun _ => 0) d =
      (if S.radial then (∫ x in Set.Icc S.lo S.hi, S.test d x)
       else ∫ x in Set.Icc S.lo S.hi, x * S.test d x : ℝ) := by
  cases hr : S.radial
  · simp only [FaceSegment.moment, hr, Bool.false_eq_true, ite_false, heightStripMoment, ite_true, mul_one, mul_zero, add_zero]
    simp_rw [← Complex.ofReal_mul, integral_complex_ofReal]
    rw [Measure.volume_eq_prod]
    have fact := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun p => (1 / (S.level - S.other)) * (p * S.test d p)) (fun _ => (1 : ℝ))
      (Set.Icc S.lo S.hi) (Set.Icc (min S.level S.other) (max S.level S.other))
    simp only [mul_one] at fact
    rw [fact, integral_const_mul, setIntegral_const, smul_eq_mul, mul_one]
    let J : ℝ := ∫ x in Set.Icc S.lo S.hi, x * S.test d x
    let width := (volume : Measure ℝ).real (Set.Icc (min S.level S.other) (max S.level S.other))
    calc
      _ = (edgeSign S.level S.other * (((1 / (S.level - S.other) : ℝ)) : ℂ) * (width : ℂ)) * (J : ℂ) := by
        change edgeSign S.level S.other * (((1 / (S.level - S.other) * J) * width : ℝ) : ℂ) = _
        push_cast
        ring
      _ = _ := by rw [width_cancel valid.other_ne, one_mul]
  · simp only [FaceSegment.moment, hr, ite_true, radialStripMoment, mul_one, mul_zero, add_zero]
    simp_rw [← Complex.ofReal_mul, integral_complex_ofReal]
    rw [Measure.volume_eq_prod]
    have fact := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun _ => (1 / (S.level - S.other))) (S.test d)
      (Set.Icc (min S.level S.other) (max S.level S.other)) (Set.Icc S.lo S.hi)
    rw [fact, setIntegral_const, smul_eq_mul]
    let J : ℝ := ∫ x in Set.Icc S.lo S.hi, S.test d x
    let width := (volume : Measure ℝ).real (Set.Icc (min S.level S.other) (max S.level S.other))
    calc
      _ = (edgeSign S.level S.other * (((1 / (S.level - S.other) : ℝ)) : ℂ) * (width : ℂ)) * (J : ℂ) := by
        change edgeSign S.level S.other * ((width * (1 / (S.level - S.other)) * J : ℝ) : ℂ) = _
        push_cast
        ring
      _ = _ := by rw [width_cancel valid.other_ne, one_mul]

private def face (S : FaceSegment) (d : ℕ) : PressureFace :=
  ⟨S.radial, S.level, S.lo, S.hi, S.testCoef, d⟩

private theorem constant_face_value (S : FaceSegment) (valid : IsFaceSegment S) (d : ℕ) :
    S.moment true (fun _ => 1) (fun _ => 0) (fun _ => 0) d =
      (((face S d).top - (face S d).bottom : ℝ) : ℂ) := by
  rw [constant_face S valid]
  congr 1
  have hmeas : S.lo ≤ S.hi := valid.lo_lt_hi.le
  cases hd : S.radial
  · let P := face S d
    have hlo := P.weighted P.low
    have hhi := P.weighted P.high
    have hadd : (∫ x in (0 : ℝ)..S.lo, x * S.test d x) +
        (∫ x in S.lo..S.hi, x * S.test d x) = ∫ x in (0 : ℝ)..S.hi, x * S.test d x := by
      have c : Continuous (fun x => x * S.test d x) := by
        unfold FaceSegment.test
        fun_prop
      exact intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable ..) (c.intervalIntegrable ..)
    change radialWeightIntegral (S.test d) S.lo = P.anti 2 S.lo at hlo
    change radialWeightIntegral (S.test d) S.hi = P.anti 2 S.hi at hhi
    unfold radialWeightIntegral at hlo hhi
    simp only [hd, Bool.false_eq_true, ite_false, face, PressureFace.top, PressureFace.bottom]
    change (∫ x in Set.Icc S.lo S.hi, x * S.test d x) = P.anti 2 S.hi - P.anti 2 S.lo
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hmeas]
    linarith
  · simpa only [hd, ite_true, face, PressureFace.top, PressureFace.bottom, sub_zero,
      intervalIntegral.integral_of_le hmeas, integral_Icc_eq_integral_Ioc,
      keySegment, FaceSegment.test] using (face S d).unweighted

/-- A constant-pressure head has only azimuth-zero pressure moments, given by the
same polynomial primitives used for the gauge direction. -/
def finitePresUnitMoment (L : CellLayout) : L.Datum → ℂ
  | .inr (.inr (.inr (.inr (.inl ⟨n,s,d⟩)))) =>
    if (n : ℤ) * L.order = 0 then
      (((face (L.presSegment s) d).top - (face (L.presSegment s) d).bottom : ℝ) : ℂ)
    else 0
  | _ => 0

theorem finitePresUnitMoment_eq (L : CellLayout) (valid : ∀ s, IsFaceSegment (L.presSegment s)) :
    finitePresUnitMoment L = presUnitMoment L := by
  funext a
  rcases a with u | u | u | u | ⟨n,s,d⟩ | u
  all_goals try rfl
  change (if (n : ℤ) * L.order = 0 then
    (((face (L.presSegment s) d).top - (face (L.presSegment s) d).bottom : ℝ) : ℂ) else 0) =
    (L.presSegment s).moment true (fun p => presMode L.order n (fun _ => 1) p.1 p.2)
      (fun _ => 0) (fun _ => 0) d
  simp_rw [constant_mode]
  split_ifs
  · exact (constant_face_value _ (valid s) _).symm
  · cases h : (L.presSegment s).radial <;>
      simp [FaceSegment.moment, h, radialStripMoment, heightStripMoment]

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}

def finiteHeadUnit (K : Fin D.mesh.count) (ι : ℤ × ℤ) : CellVars D R K → ℂ
  | .inl (.inl d) => if d.1.1 = ι then finitePresUnitMoment ((R.layouts K).layout d.1.1) d.2 else 0
  | _ => 0

theorem finiteHeadUnit_eq (K : Fin D.mesh.count) (ι : ℤ × ℤ)
    (valid : IsCellModeLayouts D.azimuthOrder D.mesh K (R.layouts K)) :
    finiteHeadUnit (R := R) K ι = headUnit D R K ι := by
  funext a
  rcases a with (d | i) | i
  · obtain ⟨_, _, _, _, hL⟩ := valid.layout_valid d.1.1 d.1.2
    simp [finiteHeadUnit, headUnit, finitePresUnitMoment_eq _ hL.presSegment_valid]
  · rfl
  · rfl

end
end AlpogeBuckmaster.Translation.AssemblyElimination
