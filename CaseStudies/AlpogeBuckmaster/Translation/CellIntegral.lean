import Auxiliary.CellIntegral
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.CellIntegral
open NumericalCertificates MeasureTheory
noncomputable section

/-- Specialization to the time axis of the authors' offset pairing. A verified
spatial enclosure at each interior time supplies the pointwise error here. -/
theorem enclose_ballPairing (c : Tensor (Coeff n)) (r : ℝ)
    (F M : ℝ → Breakdown.Space → Breakdown.Space) (ε : ℝ)
    (hi : IntervalIntegrable
      (fun t => ∫ y in Metric.closedBall (0 : Breakdown.Space) r, inner ℝ (F t y) (M t y))
      volume 0 1)
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |(∫ y in Metric.closedBall (0 : Breakdown.Space) r, inner ℝ (F t y) (M t y))
        - poly c t| ≤ ε) :
    mass c - ε ≤ Breakdown.CellReduction.Instantiation.ballPairing r F M ∧
      Breakdown.CellReduction.Instantiation.ballPairing r F M ≤ mass c + ε := by
  simpa [Breakdown.CellReduction.Instantiation.ballPairing,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    MeasureTheory.integral_Icc_eq_integral_Ioc] using enclose c hi h

/-- A one-cell spatial enclosure. Both factors can depend on time and space.
The bounds involve only the comparison polynomial, its uniform error and
the radius. Integrability is the regularity condition for applying this rule. -/
theorem ballPairing_of_pointwise (c : Tensor (Coeff n)) {r ε : ℝ} (hr : 0 ≤ r)
    (F M : ℝ → Breakdown.Space → Breakdown.Space)
    (hs : ∀ t ∈ Set.Ioo (0 : ℝ) 1, IntegrableOn (fun y => inner ℝ (F t y) (M t y))
      (Metric.closedBall (0 : Breakdown.Space) r))
    (ht : IntervalIntegrable
      (fun t => ∫ y in Metric.closedBall (0 : Breakdown.Space) r, inner ℝ (F t y) (M t y))
      volume 0 1)
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Metric.closedBall (0 : Breakdown.Space) r,
      |inner ℝ (F t y) (M t y) - poly c t| ≤ ε) :
    let V := r ^ 3 * (Real.pi * 4 / 3)
    V * (mass c - ε) ≤ Breakdown.CellReduction.Instantiation.ballPairing r F M ∧
      Breakdown.CellReduction.Instantiation.ballPairing r F M ≤ V * (mass c + ε) := by
  let S := Metric.closedBall (0 : Breakdown.Space) r
  let V := r ^ 3 * (Real.pi * 4 / 3)
  have volS : volume.real S = V := by
    simp [S, V, Measure.real, EuclideanSpace.volume_closedBall_fin_three, hr, show 0 ≤ Real.pi * 4 / 3 by positivity]
  have hfinite : volume S ≠ ⊤ := measure_closedBall_lt_top.ne
  let g := fun t => ∫ y in S, inner ℝ (F t y) (M t y)
  have bound (t : ℝ) (htime : t ∈ Set.Ioo (0 : ℝ) 1) :
      V * (poly c t - ε) ≤ g t ∧ g t ≤ V * (poly c t + ε) := by
    have lo := setIntegral_mono_on (f := fun _ => poly c t - ε)
      (integrableOn_const hfinite) (hs t htime) Metric.isClosed_closedBall.measurableSet
      (fun y hy => by linarith [(abs_le.mp (h t htime y hy)).1])
    have hi := setIntegral_mono_on (g := fun _ => poly c t + ε)
      (hs t htime) (integrableOn_const hfinite) Metric.isClosed_closedBall.measurableSet
      (fun y hy => by linarith [(abs_le.mp (h t htime y hy)).2])
    simpa only [setIntegral_const, smul_eq_mul, ← volS, S, g] using And.intro lo hi
  have hp : Continuous (poly c) := by unfold poly; fun_prop
  have hi := hp.intervalIntegrable (μ := volume) 0 1
  have hc := (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := 1) (c := ε))
  have lo := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0 : ℝ) ≤ 1)
    ((hi.sub hc).const_mul V) ht (fun t htime => (bound t htime).1)
  have up := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0 : ℝ) ≤ 1)
    ht ((hi.add hc).const_mul V) (fun t htime => (bound t htime).2)
  have hg : (∫ t in (0 : ℝ)..1, g t) = Breakdown.CellReduction.Instantiation.ballPairing r F M := by
    simp [g, S, Breakdown.CellReduction.Instantiation.ballPairing, intervalIntegral.integral_of_le,
      MeasureTheory.integral_Icc_eq_integral_Ioc]
  change V * (mass c - ε) ≤ _ ∧ _ ≤ V * (mass c + ε)
  change (∫ t in (0 : ℝ)..1, V * (poly c t - ε)) ≤ ∫ t in (0 : ℝ)..1, g t at lo
  change (∫ t in (0 : ℝ)..1, g t) ≤ ∫ t in (0 : ℝ)..1, V * (poly c t + ε) at up
  simpa [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi hc,
    intervalIntegral.integral_add hi hc, integral_poly, hg] using And.intro lo up

end

end AlpogeBuckmaster.Translation.CellIntegral
