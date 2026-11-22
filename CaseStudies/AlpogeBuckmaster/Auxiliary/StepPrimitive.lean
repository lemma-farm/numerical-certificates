import Certificate.StepPhase
import NumericalCertificates.Auxiliary
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace AlpogeBuckmaster.Translation.StepPhase
open NumericalCertificates RealNode MeasureTheory
noncomputable section

private def series : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k+1, x => series k x + x^(k+1)/(k+1 : ℕ)

/-- Real primitive of a chart monomial divided by t(1−t) on the open unit interval. -/
def monomialPrimitive (p : ℕ) (x : ℝ) :=
  (if p = 0 then Real.log x else 0) - Real.log (1-x) - series (p-1) x

private theorem cutoff (m j : ℕ) :
    let t := (2 : ℝ) * ((m : ℝ)-j) - 1
    (Real.sqrt (t^2)+t)/(2*Real.sqrt (t^2)) = if j < m then 1 else 0 := by
  intro t
  rw [Real.sqrt_sq_eq_abs]
  split
  next h =>
    have hd : (j:ℝ)+1 ≤ m := by exact_mod_cast h
    have ht : 0 < t := by dsimp [t]; linarith
    rw [abs_of_pos ht, div_eq_one_iff_eq (by positivity)]
    ring
  next h =>
    have hd : (m:ℝ) ≤ j := by exact_mod_cast (Nat.le_of_not_gt h)
    have ht : t < 0 := by dsimp [t]; linarith
    simp [abs_of_neg ht]

private theorem series_eval (d m : ℕ) (p : Expr V .int) (x : Expr V .real)
    (env : ∀ {a}, V a → Scalar a) (hm : p.eval env = (m : ℤ)) :
    (primitiveSeries p x d).eval env = series (min d (m-1)) (x.eval env) := by
  induction d with
  | zero => simp [primitiveSeries,series]; rfl
  | succ k ih =>
    let t := (2 : ℝ)*(((p.eval env - (k+1 : ℕ) : ℤ) : ℝ))-1
    change (primitiveSeries p x k).eval env + (Real.sqrt (t^2)+t)/(2*Real.sqrt (t^2)) *
      (x.eval env)^(k+1)/((k+1 : ℕ) : ℝ) = _
    have select : (Real.sqrt (t^2)+t)/(2*Real.sqrt (t^2)) = if k+1<m then 1 else 0 := by
      simpa [t,hm] using cutoff m (k+1)
    rw [ih,select]
    split
    next h =>
      rw [Nat.min_eq_left (by omega : k ≤ m-1), Nat.min_eq_left (by omega : k+1 ≤ m-1)]
      simp [series]
    next h =>
      rw [Nat.min_eq_right (by omega : m-1 ≤ k), Nat.min_eq_right (by omega : m-1 ≤ k+1)]
      simp

theorem primitive_eval (d m : ℕ) (p : Expr V .int) (x : Expr V .real)
    (env : ∀ {a}, V a → Scalar a) (hm : p.eval env = (m : ℤ)) (hd : m ≤ d) :
    (primitive d p x).eval env = monomialPrimitive m (x.eval env) := by
  change ((if p.eval env - 0 = 0 then 1 else 0 : ℤ) : ℝ)*Real.log (x.eval env) -
    Real.log (1-x.eval env) - (primitiveSeries p x d).eval env = _
  rw [hm,series_eval d m p x env hm,Nat.min_eq_right (by omega)]
  by_cases hz : m=0 <;> simp [monomialPrimitive,hz]

private theorem value_deriv (p : ℕ) (x : ℝ) (hx : 0 < x) (h1 : x < 1) :
    HasDerivAt (monomialPrimitive p) (x^p/(x*(1-x))) x := by
  have hn : 1-x ≠ 0 := by linarith
  have hlog := ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).log hn
  change HasDerivAt (fun y => Real.log (1-y)) ((0-1)/(1-x)) x at hlog
  induction p with
  | zero =>
    have h := (Real.hasDerivAt_log hx.ne').sub hlog
    convert h using 1
    · funext z; simp [monomialPrimitive,series]
    · field_simp; ring
  | succ k ih =>
    cases k with
    | zero =>
      convert hlog.neg using 1
      · funext z; simp [monomialPrimitive,series]
      · field_simp; ring
    | succ k =>
      have hp := ((hasDerivAt_id x).pow (k+1)).div_const ((k+1 : ℕ) : ℝ)
      have h := ih.sub hp
      convert h using 1
      · funext z; simp [monomialPrimitive,series]; ring
      · have hc : ((k+1 : ℕ) : ℝ) ≠ 0 := by positivity
        simp only [id_eq, Nat.add_sub_cancel, mul_one] 
        field_simp [hx.ne',hn,hc]
        ring

private theorem integral_monomial (p : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    (∫ t in a..b, t^p/(t*(1-t))) = monomialPrimitive p b - monomialPrimitive p a := by
  have inCell (x : ℝ) (hx : x ∈ Set.uIcc a b) : 0 < x ∧ x < 1 := by
    rw [Set.uIcc_of_le hab] at hx
    exact ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    exact value_deriv p x (inCell x hx).1 (inCell x hx).2
  · apply ContinuousOn.intervalIntegrable
    apply (continuous_id.pow p).continuousOn.div ((continuous_id.mul (continuous_const.sub continuous_id)).continuousOn)
    intro x hx
    obtain ⟨h0,h1⟩ := inCell x hx
    exact mul_ne_zero h0.ne' (sub_ne_zero.mpr h1.ne')

private def gate (a b : ℤ) : ℝ := ((if a-b=0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_fin (a b : Fin k) : gate a.val b.val = if a=b then 1 else 0 := by
  by_cases e : a=b <;> simp [gate,sub_eq_zero,e,Fin.ext_iff.symm]

/-- The actual contraction skips cell zero and reads every remaining row once,
including its constant monomial and its declared highest degree. -/
theorem valueStep_eval (c : Slot Γ (Mat (n+2) (d+1))) (lo stop : Slot Γ (Vec (n+1)))
    (env : Tuple Tensor Γ) (o : Coord []) :
    (valueStep c lo stop).eval env o = ∑ i : Fin (n+1), ∑ p : Fin (d+1),
      env.get c (pairCoord i.succ p) * (monomialPrimitive p.val (env.get stop (vecCoord i)) -
        monomialPrimitive p.val (env.get lo (vecCoord i))) := by
  classical
  let term (u : Coord [n+2,d+1]) (a b : Coord [n+1]) :=
    gate (u 0).val (a 0).succ.val * env.get c u *
      (monomialPrimitive (u 1).val (env.get stop b) - monomialPrimitive (u 1).val (env.get lo a)) *
      gate (a 0).val (b 0).val
  trans ∑ u : Coord [n+2,d+1], ∑ a : Coord [n+1], ∑ b : Coord [n+1], term u a b
  · change (∑ u : Coord [n+2,d+1], ∑ a : Coord [n+1], ∑ b : Coord [n+1], _) = _
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    change gate (u 0).val ((a 0).val+1) * env.get c u *
      (((primitive d _ _).eval _) - ((primitive d _ _).eval _)) * gate (a 0).val (b 0).val = _
    have hd : (u 1).val ≤ d := Nat.le_of_lt_succ (u 1).isLt
    rw [primitive_eval d (u 1).val _ _ _ rfl hd, primitive_eval d (u 1).val _ _ _ rfl hd]
    rw [show ((a 0).val + 1 : ℤ) = (a 0).succ.val by change _ = (((a 0).val+1 : ℕ) : ℤ); omega]
    rfl
  · simp_rw [sumMatrix,sumVector]
    change (∑ h : Fin (n+2), ∑ p : Fin (d+1), ∑ i : Fin (n+1), ∑ j : Fin (n+1),
      gate h.val i.succ.val * env.get c (pairCoord h p) *
        (monomialPrimitive p.val (env.get stop (vecCoord j)) - monomialPrimitive p.val (env.get lo (vecCoord i))) *
        gate i.val j.val) = _
    simp_rw [gate_fin]
    rw [Fin.sum_univ_succ]
    have hz (j : Fin (n+1)) : (0 : Fin (n+2)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    simp [ite_mul,mul_ite,hz]

/-- On any noninitial cell, the difference of the DSL primitives is the exact
integral of the selected monomial in the normalized chart coordinate. -/
theorem primitive_integral {d : ℕ} (i : Fin (d+1)) (p : Expr V .int) (lo hi : Expr V .real)
    (env : ∀ {a}, V a → Scalar a) (hp : p.eval env = (i.val : ℤ))
    (hlo : 0 < lo.eval env) (horder : lo.eval env ≤ hi.eval env) (hhi : hi.eval env < 1) :
    (primitive d p hi).eval env - (primitive d p lo).eval env =
      ∫ t in lo.eval env..hi.eval env, t^i.val/(t*(1-t)) := by
  have hd := Nat.le_of_lt_succ i.isLt
  rw [primitive_eval d i.val p hi env hp hd,primitive_eval d i.val p lo env hp hd]
  exact (integral_monomial i.val hlo horder hhi).symm

/-- The same primitive after the chart substitution in the paper's radial
integral. Positive lower radius is sufficient because the first piece is zero. -/
private theorem radial_integral (p : ℕ) {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b) :
    (∫ r in a..b, (r/(r+L))^p/r) = monomialPrimitive p (b/(b+L)) - monomialPrimitive p (a/(a+L)) := by
  let chart (r : ℝ) := r/(r+L)
  have pos (x : ℝ) (hx : x ∈ Set.uIcc a b) : 0 < x := by
    rw [Set.uIcc_of_le hab] at hx
    exact ha.trans_le hx.1
  change _ = (fun r => monomialPrimitive p (chart r)) b - (fun r => monomialPrimitive p (chart r)) a
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    have h := pos x hx
    have hden := add_pos h hL
    have hc : 0 < chart x := div_pos h hden
    have hc1 : chart x < 1 := (div_lt_one hden).2 (by linarith)
    have hd := (hasDerivAt_id x).div ((hasDerivAt_id x).add_const L) hden.ne'
    change HasDerivAt chart ((1*(x+L)-x*1)/(x+L)^2) x at hd
    convert (value_deriv p (chart x) hc hc1).comp x hd using 1
    · rfl
    · have hdiff : 1 - chart x = L/(x+L) := by unfold chart; field_simp; ring
      rw [hdiff]
      unfold chart
      field_simp [h.ne',hden.ne',hL.ne']
      ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div _ continuous_id.continuousOn (fun x hx => (pos x hx).ne')
    exact (continuous_id.continuousOn.div (continuous_id.add continuous_const).continuousOn
      (fun x hx => (add_pos (pos x hx) hL).ne')).pow p

/-- A cell contribution in physical radius, evaluated by the certificate's
actual scalar expressions at the normalized lower and upper endpoints. -/
theorem primitive_radial_integral {d : ℕ} (i : Fin (d+1)) (p : Expr V .int) (lo hi : Expr V .real)
    (env : ∀ {a}, V a → Scalar a) (hp : p.eval env = (i.val : ℤ))
    {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b)
    (hl : lo.eval env = a/(a+L)) (hh : hi.eval env = b/(b+L)) :
    (primitive d p hi).eval env - (primitive d p lo).eval env =
      ∫ r in a..b, (r/(r+L))^i.val/r := by
  have hd := Nat.le_of_lt_succ i.isLt
  rw [primitive_eval d i.val p hi env hp hd,primitive_eval d i.val p lo env hp hd,hl,hh]
  exact (radial_integral i.val hL ha hab).symm

/-- Inverse of the radial chart t = r/(r+L) on 0 < t < 1. -/
def chartRadius (L t : ℝ) := L*t/(1-t)

private theorem chart_inverse {L t : ℝ} (hL : 0 < L) (ht : t < 1) :
    chartRadius L t / (chartRadius L t + L) = t := by
  unfold chartRadius
  have h1 : 1-t ≠ 0 := by linarith
  have pos : L*t + L*(1-t) ≠ 0 := by nlinarith
  field_simp
  nlinarith

/-- The contraction is the sum of the physical-radius integrals of the
finite polynomials in its coefficient rows. The endpoints may coincide. -/
theorem valueStep_integral (c : Slot Γ (Mat (n+2) (d+1))) (lo stop : Slot Γ (Vec (n+1)))
    (env : Tuple Tensor Γ) (o : Coord []) {L : ℝ} (hL : 0 < L)
    (bounds : ∀ i : Fin (n+1), 0 < env.get lo (vecCoord i) ∧
      env.get lo (vecCoord i) ≤ env.get stop (vecCoord i) ∧ env.get stop (vecCoord i) < 1) :
    (valueStep c lo stop).eval env o = ∑ i : Fin (n+1),
      ∫ r in chartRadius L (env.get lo (vecCoord i))..chartRadius L (env.get stop (vecCoord i)),
        (∑ p : Fin (d+1), env.get c (pairCoord i.succ p) * (r/(r+L))^p.val)/r := by
  rw [valueStep_eval]
  apply Finset.sum_congr rfl
  intro i _
  let l := env.get lo (vecCoord i)
  let u := env.get stop (vecCoord i)
  let a := chartRadius L l
  let b := chartRadius L u
  let coeff (p : Fin (d+1)) := env.get c (pairCoord i.succ p)
  obtain ⟨hl,hle,hu⟩ := bounds i
  change 0 < l at hl
  change l ≤ u at hle
  change u < 1 at hu
  have ha : 0 < a := div_pos (mul_pos hL hl) (sub_pos.mpr (hle.trans_lt hu))
  have hab : a ≤ b := by
    apply (div_le_div_iff₀ (sub_pos.mpr (hle.trans_lt hu)) (sub_pos.mpr hu)).2
    nlinarith [mul_le_mul_of_nonneg_left hle hL.le]
  let f (p : Fin (d+1)) (r : ℝ) := coeff p * ((r/(r+L))^p.val/r)
  have integrable (p : Fin (d+1)) : IntervalIntegrable (f p) volume a b := by
    have pos (r : ℝ) (hr : r ∈ Set.uIcc a b) : 0 < r := by
      rw [Set.uIcc_of_le hab] at hr
      exact ha.trans_le hr.1
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul
    apply ContinuousOn.div _ continuous_id.continuousOn (fun x h => (pos x h).ne')
    exact (continuous_id.continuousOn.div (continuous_id.add continuous_const).continuousOn
      (fun x h => (add_pos (pos x h) hL).ne')).pow _
  calc
    _ = ∑ p : Fin (d+1), ∫ r in a..b, f p r := by
      apply Finset.sum_congr rfl
      intro p _
      rw [show (∫ r in a..b, f p r) = coeff p * ∫ r in a..b, (r/(r+L))^p.val/r from
        intervalIntegral.integral_const_mul _ _]
      rw [radial_integral p.val hL ha hab,chart_inverse hL hu,chart_inverse hL (hle.trans_lt hu)]
    _ = ∫ r in a..b, ∑ p : Fin (d+1), f p r :=
      (intervalIntegral.integral_finsetSum (fun p _ => integrable p)).symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro r _
      change (∑ p : Fin (d+1), coeff p * ((r/(r+L))^p.val/r)) =
        (∑ p : Fin (d+1), coeff p * (r/(r+L))^p.val)/r
      rw [Finset.sum_div]
      simp only [mul_div_assoc]


end
end AlpogeBuckmaster.Translation.StepPhase
