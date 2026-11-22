import PaperDefinitions
import Translation.Scalars
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace AlpogeBuckmaster.Translation.CellIntegral
open NumericalCertificates
open MeasureTheory

/-- Monomial coefficients on one normalized cell axis, in increasing order. -/
abbrev Coeff (n : Nat) : TensorTy := ⟨.real, [n]⟩

def value (n : Nat) : TensorMap [Coeff n, R0] [R0] :=
  tensorMap [coef, point] =>
    letTensor v : R0 := ∑ᵀ () over [coef[i] as c, point[] as x] => c * x ^ NatExpr.ofInt i;
    yieldTensors [v]

def moment (n : Nat) : TensorMap [Coeff n] [R0] :=
  tensorMap [coef] =>
    letTensor m : R0 := ∑ᵀ () over [coef[i] as c] => c / Expr.toReal (i + 1);
    yieldTensors [m]

noncomputable section

def poly (c : Tensor (Coeff n)) (x : ℝ) : ℝ :=
  ∑ i : Coord [n], c i * x ^ (i 0).val

def mass (c : Tensor (Coeff n)) : ℝ :=
  ∑ i : Coord [n], c i / ((i 0).val + 1 : ℝ)

theorem value_eval (c : Tensor (Coeff n)) (x : ℝ) (o : Coord []) :
    ((value n).eval (.cons c (.cons (fun _ => x) .nil))).get .here o = poly c x := by
  change (∑ i : Coord [n], ∑ _ : Coord [], c i * x ^ ((i 0).val : ℤ).toNat) = _
  simp [poly, Coord]

theorem moment_eval (c : Tensor (Coeff n)) (o : Coord []) :
    ((moment n).eval (.cons c .nil)).get .here o = mass c := by
  change (∑ i : Coord [n], c i / (((i 0).val : ℤ) + 1 : ℤ)) = _
  simp [mass]

theorem integral_poly (c : Tensor (Coeff n)) :
    (∫ x in (0 : ℝ)..1, poly c x) = mass c := by
  unfold poly mass
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp [div_eq_mul_inv]
  · intro i _
    exact (continuous_const.mul (continuous_id.pow _)).intervalIntegrable ..

/-- A uniform error on the unit cell encloses the integral in both directions.
The polynomial and its exact moment use the same coefficient tensor. -/
theorem enclose (c : Tensor (Coeff n)) {g : ℝ → ℝ} {ε : ℝ}
    (hg : IntervalIntegrable g volume 0 1)
    (h : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |g x - poly c x| ≤ ε) :
    mass c - ε ≤ (∫ x in (0 : ℝ)..1, g x) ∧
      (∫ x in (0 : ℝ)..1, g x) ≤ mass c + ε := by
  have hp : Continuous (poly c) := by unfold poly; fun_prop
  have hi := hp.intervalIntegrable (μ := volume) 0 1
  constructor
  · have hle := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0 : ℝ) ≤ 1)
        (hi.sub (intervalIntegrable_const (c := ε))) hg (fun x hx => by
          have := (abs_le.mp (h x hx)).1
          linarith)
    simpa [intervalIntegral.integral_sub hi intervalIntegrable_const, integral_poly] using hle
  · have hle := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0 : ℝ) ≤ 1)
        hg (hi.add (intervalIntegrable_const (c := ε))) (fun x hx => by
          have := (abs_le.mp (h x hx)).2
          linarith)
    simpa [intervalIntegral.integral_add hi intervalIntegrable_const, integral_poly] using hle

/-- Exact pairing of two real polynomial factors on the normalized axis.
The contraction performs the monomial convolution without a product table. -/
def pairing (m n : Nat) : TensorMap [Coeff m, Coeff n] [R0] :=
  tensorMap [left, right] =>
    letTensor z : R0 := ∑ᵀ () over [left[i] as a, right[j] as b] =>
      a * b / Expr.toReal (i+j+1);
    yieldTensors [z]

theorem pairing_eval (a : Tensor (Coeff m)) (b : Tensor (Coeff n)) (o : Coord []) :
    ((pairing m n).eval (.cons a (.cons b .nil))).get .here o =
      ∫ x in (0 : ℝ)..1, poly a x * poly b x := by
  change (∑ i : Coord [m], ∑ j : Coord [n],
    a i * b j / (((i 0).val + (j 0).val + 1 : ℤ) : ℝ)) = _
  have term (i : Coord [m]) (j : Coord [n]) (x : ℝ) :
      a i * x ^ (i 0).val * (b j * x ^ (j 0).val) =
        (a i * b j) * x ^ ((i 0).val + (j 0).val) := by rw [pow_add]; ring
  simp only [poly, Finset.sum_mul]
  simp only [Finset.mul_sum, term]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp [div_eq_mul_inv]
    · intro j _
      exact (continuous_const.mul (continuous_id.pow _)).intervalIntegrable ..
  · intro i _
    exact (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_id.pow _)).intervalIntegrable ..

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
