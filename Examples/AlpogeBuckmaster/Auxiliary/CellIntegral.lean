import Certificate.CellIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace AlpogeBuckmaster.Translation.CellIntegral
open NumericalCertificates
open MeasureTheory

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

end
end AlpogeBuckmaster.Translation.CellIntegral
