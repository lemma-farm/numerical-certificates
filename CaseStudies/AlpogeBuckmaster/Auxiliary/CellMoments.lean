import Certificate.CellPolynomials
import NumericalCertificates.Auxiliary
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

namespace AlpogeBuckmaster.Translation.CellPolynomials
open NumericalCertificates MeasureTheory
noncomputable section

private def mu (n : ℕ) : ℝ := if Even n then 2/(n+1 : ℝ) else 0

private theorem integral_mu (n : ℕ) : (∫ x in (-1 : ℝ)..1, x^n) = mu n := by
  rw [integral_pow, pow_succ (-1 : ℝ)]
  rcases Nat.even_or_odd n with h|h
  · simp [mu, h, h.neg_one_pow]
    ring
  · simp [mu, Nat.not_even_iff_odd.mpr h, h.neg_one_pow]

private theorem moment_eval {V : Kind → Type} (e : Expr V .int) (env : ∀ {k}, V k → Scalar k)
    {n : ℕ} (h : e.eval env = n) : (moment e).eval env = mu n := by
  change 2 * ((if e.eval env % 2 = 0 then 1 else 0 : ℤ) : ℝ) / ((e.eval env + 1 : ℤ) : ℝ) = _
  rw [h]
  have parity : ((n : ℤ) % 2 = 0) ↔ Even n := by
    rw [Nat.even_iff]
    omega
  by_cases hn : Even n <;> simp [mu,parity,hn]

def referenceCoordinate (a b x : ℝ) : ℝ := (2*x-a-b)/(b-a)

private theorem affine_integral (f : ℝ → ℝ) (a b : ℝ) :
    (∫ x in a..b, f x) =
      (b-a)/2 * ∫ u in (-1 : ℝ)..1, f ((b-a)/2*u+(b+a)/2) := by
  have e := intervalIntegral.smul_integral_comp_mul_add (a := (-1 : ℝ)) (b := 1) f ((b-a)/2) ((b+a)/2)
  rw [show (b-a)/2 * (-1) + (b+a)/2 = a by ring,
    show (b-a)/2 * 1 + (b+a)/2 = b by ring] at e
  exact e.symm

private theorem coordinate_on_cell {a b : ℝ} (hab : a < b) (u : ℝ) :
    referenceCoordinate a b ((b-a)/2*u+(b+a)/2) = u := by
  unfold referenceCoordinate
  apply (div_eq_iff (sub_ne_zero.mpr hab.ne')).2
  ring

private theorem vertical_integral {a b : ℝ} (hab : a < b) (n : ℕ) :
    (∫ x in a..b, (referenceCoordinate a b x)^n) = (b-a)/2 * mu n := by
  rw [affine_integral]
  simp_rw [coordinate_on_cell hab, integral_mu]

private theorem radial_integral {a b : ℝ} (hab : a < b) (n : ℕ) :
    (∫ x in a..b, x * (referenceCoordinate a b x)^n) =
      (b-a)/2 * ((b+a)/2 * mu n + (b-a)/2 * mu (n+1)) := by
  rw [affine_integral]
  simp_rw [coordinate_on_cell hab]
  have expand (x : ℝ) : ((b-a)/2*x+(b+a)/2)*x^n = (b+a)/2*x^n + (b-a)/2*x^(n+1) := by
    rw [pow_succ]; ring
  simp_rw [expand]
  have h₁ : IntervalIntegrable (fun x : ℝ => (b+a)/2*x^n) volume (-1) 1 :=
    (continuous_const.mul (continuous_id.pow _)).intervalIntegrable ..
  have h₂ : IntervalIntegrable (fun x : ℝ => (b-a)/2*x^(n+1)) volume (-1) 1 :=
    (continuous_const.mul (continuous_id.pow _)).intervalIntegrable ..
  rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_mu, integral_mu]

def endpoints (a b : ℝ) : Tuple Tensor [R0,R0] := .cons (fun _ => a) (.cons (fun _ => b) .nil)

private def parityMoment (n : ℤ) : ℝ := 2 * ((if n % 2 = 0 then 1 else 0 : ℤ) : ℝ) / ((n+1 : ℤ) : ℝ)

private theorem parityMoment_nat (n : ℕ) : parityMoment n = mu n :=
  moment_eval (V := fun _ => Empty) (.integer n) (fun v => nomatch v) rfl

/-- Each entry consumed by the Gram contraction is the exact vertical monomial integral. -/
theorem verticalMoments_integral (d : ℕ) {a b : ℝ} (hab : a < b) (i j : Fin (d+1)) :
    (verticalMoments d .here (.next .here)).eval (endpoints a b) (pairCoord i j) =
      ∫ x in a..b, (referenceCoordinate a b x)^(i.val+j.val) := by
  rw [vertical_integral hab]
  change (∑ _ : Coord [], ∑ _ : Coord [], (b-a)/2 * parityMoment ((i.val : ℤ)+j.val)) = _
  rw [← Nat.cast_add, parityMoment_nat]
  simp [Coord]

/-- The radial table integrates against r dr, also on cells touching the axis. -/
theorem radialMoments_integral (d : ℕ) {a b : ℝ} (hab : a < b) (i j : Fin (d+1)) :
    (radialMoments d .here (.next .here)).eval (endpoints a b) (pairCoord i j) =
      ∫ x in a..b, x * (referenceCoordinate a b x)^(i.val+j.val) := by
  rw [radial_integral hab]
  change (∑ _ : Coord [], ∑ _ : Coord [], (b-a)/2 * ((b+a)/2 * parityMoment ((i.val : ℤ)+j.val) +
    (b-a)/2 * parityMoment ((i.val : ℤ)+j.val+1))) = _
  have h₀ := parityMoment_nat (i.val+j.val)
  have h₁ := parityMoment_nat (i.val+j.val+1)
  push_cast at h₀ h₁
  simp [h₀,h₁,Coord]

/-- The product used for a pair of monomials in the cell Gram matrix is their
exact cylindrical moment over the closed physical rectangle. -/
theorem rectangle_moment {dr dz : ℕ} {a b c d : ℝ} (hr : a < b) (hz : c < d)
    (i j : Fin (dr+1)) (k l : Fin (dz+1)) :
    (radialMoments dr .here (.next .here)).eval (endpoints a b) (pairCoord i j) *
    (verticalMoments dz .here (.next .here)).eval (endpoints c d) (pairCoord k l) =
    ∫ x in Set.Icc a b ×ˢ Set.Icc c d,
      (x.1 * referenceCoordinate a b x.1 ^ (i.val+j.val)) * referenceCoordinate c d x.2 ^ (k.val+l.val) := by
  rw [radialMoments_integral _ hr, verticalMoments_integral _ hz,
    intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hz.le,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
    Measure.volume_eq_prod]
  exact (setIntegral_prod_mul (fun t : ℝ => t * referenceCoordinate a b t ^ (i.val+j.val))
    (fun t : ℝ => referenceCoordinate c d t ^ (k.val+l.val)) _ _).symm

end
end AlpogeBuckmaster.Translation.CellPolynomials
