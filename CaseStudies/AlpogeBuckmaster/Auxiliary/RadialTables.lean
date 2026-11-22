import Auxiliary.RadialBudget
import Certificate.ShiftEnclosure

namespace AlpogeBuckmaster.Translation.ShiftEnclosure
open NumericalCertificates RealNode MeasureTheory
noncomputable section

private def gate (i j : ℤ) : ℝ := ((if i - j = 0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_fin (i j : Fin n) : gate i.val j.val = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [gate, sub_eq_zero, h, show i.val = j.val ↔ i = j from Fin.ext_iff.symm]

/-- A slice entry is the corresponding entry of the shared witness, including
the first and last entries of a block ending exactly at the witness boundary. -/
theorem slice_eval (w : Slot Γ (Vec m)) (env : Tuple Tensor Γ) (offset : ℕ) (h : offset+l ≤ m)
    (i : Fin l) : (slice w offset).eval env (vecCoord i) =
      env.get w (vecCoord ⟨offset+i.val, by omega⟩) := by
  let atIndex : Fin m := ⟨offset+i.val, by omega⟩
  change (∑ u : Coord [m], gate (u 0).val ((offset : ℤ)+i.val) * env.get w u) = _
  rw [sumVector]
  have pos : ((offset : ℤ)+i.val) = (atIndex.val : ℤ) := by simp [atIndex]
  simp_rw [pos]
  change (∑ j : Fin m, gate j.val atIndex.val * env.get w (vecCoord j)) = _
  simp_rw [gate_fin]
  simp [ite_mul]
  rfl

private def mx (a c : ℝ) := (a+c+Real.sqrt ((a-c)^2))/2

private theorem mx_eq (a c : ℝ) : mx a c = max a c := by
  unfold mx
  rw [Real.sqrt_sq_eq_abs]
  rcases le_total a c with h|h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

set_option maxHeartbeats 1500000 in
/-- The DSL mass is exactly the shell and exterior cost used by the radial
integral bound. Only the first m+2 entries of either sequence are read. -/
theorem mass_eval (m p : ℕ) (hp : 2 ≤ p) (knots heights : Slot Γ (Vec (m+2))) (env : Tuple Tensor Γ)
    (r b : ℕ → ℝ)
    (hr : ∀ i : Fin (m+2), env.get knots (vecCoord i) = r i)
    (hb : ∀ i : Fin (m+2), env.get heights (vecCoord i) = b i) (o : Coord []) :
    (mass m p knots heights).eval env o =
      (∑ i ∈ Finset.range (m+1), 4 * Real.pi * (r (i+1)^3-r i^3) *
        (max (b i) (b (i+1)))^p / 3) +
      4 * Real.pi * (b (m+1)^p * r (m+1)^3 / (2*p-3 : ℕ)) := by
  let cost (i j : ℤ) (ri rj bi bj : ℝ) :=
    4*Real.pi*(gate j (i+1) * (rj^3-ri^3) * (mx bi bj)^p / 3 +
      gate i ((m : ℤ)+1) * gate j i * ri^3 * bi^p / ((2*(p : ℤ)-3 : ℤ) : ℝ))
  change (∑ i : Coord [m+2], ∑ j : Coord [m+2], ∑ u : Coord [m+2], ∑ v : Coord [m+2],
    cost (i 0).val (j 0).val (env.get knots i) (env.get knots j) (env.get heights u) (env.get heights v) *
      gate (i 0).val (u 0).val * gate (j 0).val (v 0).val) = _
  simp_rw [sumVector]
  change (∑ i : Fin (m+2), ∑ j : Fin (m+2), ∑ u : Fin (m+2), ∑ v : Fin (m+2),
    cost i.val j.val (env.get knots (vecCoord i)) (env.get knots (vecCoord j))
      (env.get heights (vecCoord u)) (env.get heights (vecCoord v)) *
      gate i.val u.val * gate j.val v.val) = _
  simp only [gate_fin]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  trans ∑ i : Fin (m+2), ∑ j : Fin (m+2), cost i.val j.val (r i) (r j) (b i) (b j)
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hr i, hr j, hb i, hb j]
  let shell (i : ℕ) := 4 * Real.pi * (r (i+1)^3-r i^3) * (max (b i) (b (i+1)))^p / 3
  rw [Fin.sum_univ_castSucc]
  have interior (i : Fin (m+1)) :
      (∑ j : Fin (m+2), cost i.castSucc.val j.val (r i.castSucc) (r j) (b i.castSucc) (b j)) =
      shell i := by
    have notLast : gate (i.castSucc.val : ℤ) ((m : ℤ)+1) = 0 := by
      simp [gate, sub_eq_zero, show (i.val : ℤ) ≠ (m : ℤ)+1 by omega]
    have nextIndex (j : Fin (m+2)) : gate j.val ((i.castSucc.val : ℤ)+1) = if j = i.succ then 1 else 0 := by
      convert gate_fin j i.succ using 2; simp
    simp only [cost, notLast, nextIndex, zero_mul, zero_div, add_zero, ite_mul, ite_div, mul_ite,
      one_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [shell, mx_eq]
    ring
  simp_rw [interior]
  rw [Fin.sum_univ_eq_sum_range shell]
  apply congrArg (_ + ·)
  let last := Fin.last (m+1)
  have past (j : Fin (m+2)) : gate (j.val : ℤ) ((last.val : ℤ)+1) = 0 := by
    have h : (j.val : ℤ) ≠ (last.val : ℤ)+1 := by dsimp [last]; omega
    simp [gate, sub_eq_zero, h]
  have atLast : gate (last.val : ℤ) ((m : ℤ)+1) = 1 := by simp [gate, last]
  change (∑ j : Fin (m+2), cost last.val j.val (r last) (r j) (b last) (b j)) = _
  have denom : ((2*(p : ℤ)-3 : ℤ) : ℝ) = ((2*p-3 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 3 ≤ 2*p)]
    push_cast
    ring
  simp only [cost, past, atLast, gate_fin, ite_mul, ite_div, mul_ite, one_mul, zero_mul,
    zero_div, mul_zero, zero_add, Finset.sum_ite_eq', Finset.mem_univ, ite_true, denom]
  dsimp [last]
  ring

/-- Read a packed block as a sequence for the radial integration theorem. -/
def packedEntry (w : Tensor (Vec width)) (offset i : ℕ) : ℝ :=
  if h : offset+i < width then w (vecCoord ⟨offset+i,h⟩) else 0

theorem slice_packedEntry (w : Slot Γ (Vec width)) (env : Tuple Tensor Γ)
    (offset : ℕ) (h : offset+l ≤ width) (i : Fin l) :
    (slice w offset).eval env (vecCoord i) = packedEntry (env.get w) offset i := by
  rw [slice_eval w env offset h i]
  simp [packedEntry, show offset+i.val < width by omega]

/-- Both tables used in this mass calculation are slices of one finite tensor. -/
theorem mass_after_slices (m p : ℕ) (hp : 2 ≤ p) (w : Slot Γ (Vec width))
    (env : Tuple Tensor Γ) (knots heights : ℕ) (hk : knots+(m+2) ≤ width)
    (hb : heights+(m+2) ≤ width) (o : Coord []) :
    let r := packedEntry (env.get w) knots
    let b := packedEntry (env.get w) heights
    let rs := (slice (l := m+2) w knots).eval env
    let bs := (slice (l := m+2) w heights).eval env
    (mass m p (.next .here) .here).eval (.cons bs (.cons rs env)) o =
      (∑ i ∈ Finset.range (m+1), 4 * Real.pi * (r (i+1)^3-r i^3) *
        (max (b i) (b (i+1)))^p / 3) +
      4 * Real.pi * (b (m+1)^p * r (m+1)^3 / (2*p-3 : ℕ)) := by
  apply mass_eval m p hp
  · exact slice_packedEntry w env knots hk
  · exact slice_packedEntry w env heights hb

private def mn (a c : ℝ) := (a+c-Real.sqrt ((a-c)^2))/2

private theorem mn_eq (a c : ℝ) : mn a c = min a c := by
  unfold mn
  rw [Real.sqrt_sq_eq_abs]
  rcases le_total a c with h|h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- Formula computed by the radial envelope, including its inverse-square continuation. -/
def radialEnvelope (n : ℕ) (r b : ℕ → ℝ) (x : ℝ) :=
  b 0 + (∑ j ∈ Finset.range n, (b (j+1)-b j) * min 1 (max 0 ((x-r j)/(r (j+1)-r j)))) +
    b n * ((r n / max (r n) x)^2 - 1)

set_option maxHeartbeats 1500000 in
theorem envelope_eval (m : ℕ) (heights knots : Slot Γ (Vec (m+2))) (radius : Slot Γ R0)
    (env : Tuple Tensor Γ) (r b : ℕ → ℝ) (x : ℝ)
    (hr : ∀ i : Fin (m+2), env.get knots (vecCoord i) = r i)
    (hb : ∀ i : Fin (m+2), env.get heights (vecCoord i) = b i)
    (hx : ∀ o, env.get radius o = x) (o : Coord []) :
    (envelope m heights knots radius).eval env o = radialEnvelope (m+1) r b x := by
  let kernel (i j l : ℤ) (v lo hi t : ℝ) :=
    v * (gate i 0 * gate j 0 * gate l 0 +
      gate l (j+1) * (gate i l - gate i j) * mn 1 (mx 0 ((t-lo)/(hi-lo))) +
      gate i ((m : ℤ)+1) * gate j i * gate l i * ((lo/mx lo t)^2-1))
  change (∑ i : Coord [m+2], ∑ j : Coord [m+2], ∑ l : Coord [m+2], ∑ a : Coord [],
    kernel (i 0).val (j 0).val (l 0).val (env.get heights i) (env.get knots j)
      (env.get knots l) (env.get radius a)) = _
  simp_rw [sumVector]
  trans ∑ i : Fin (m+2), ∑ j : Fin (m+2), ∑ l : Fin (m+2),
    kernel i.val j.val l.val (b i) (r j) (r l) x
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    rw [hr j, hr l, hb i]
    trans ∑ _ : Coord [], kernel i.val j.val l.val (b i) (r j) (r l) x
    · apply Finset.sum_congr rfl
      intro a _
      rw [hx a]
      rfl
    simp [Coord]
  let u (j l : ℕ) := min 1 (max 0 ((x-r j)/(r l-r j)))
  let T (j : ℕ) := (r j / max (r j) x)^2-1
  let last := Fin.last (m+1)
  let z : Fin (m+2) := 0
  let factor (j l : Fin (m+2)) := gate l.val ((j.val : ℤ)+1) * u j l
  have expand (i j l : Fin (m+2)) :
      kernel i.val j.val l.val (b i) (r j) (r l) x =
        (if l=z then if j=z then if i=z then b i else 0 else 0 else 0) +
        ((if i=l then b i * factor j l else 0) - (if i=j then b i * factor j l else 0)) +
        (if l=i then if j=i then if i=last then b i*T j else 0 else 0 else 0) := by
    have gz (a : Fin (m+2)) : gate a.val 0 = if a=z then 1 else 0 := gate_fin a z
    have gl (a : Fin (m+2)) : gate a.val ((m : ℤ)+1) = if a=last then 1 else 0 := by
      convert gate_fin a last using 2; simp [last]
    simp only [kernel, mx_eq, mn_eq]
    change b i * (gate i.val 0 * gate j.val 0 * gate l.val 0 +
      gate l.val ((j.val : ℤ)+1) * (gate i.val l.val - gate i.val j.val) * u j l +
      gate i.val ((m : ℤ)+1) * gate j.val i.val * gate l.val i.val * T j) = _
    simp only [gz, gl, gate_fin, factor, mul_add, mul_sub, sub_mul, ite_mul, mul_ite,
      zero_mul, one_mul, mul_zero, mul_one]
  simp_rw [expand]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  change b 0 + ((∑ i : Fin (m+2), ∑ j : Fin (m+2), b i * factor j i) -
      ∑ j : Fin (m+2), ∑ l : Fin (m+2), b j * factor j l) + b (m+1)*T (m+1) = _
  rw [Finset.sum_comm (f := fun i j : Fin (m+2) => b i * factor j i)]
  simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
  let term (j : ℕ) := (b (j+1)-b j)*u j (j+1)
  change b 0 + _ + b (m+1)*T (m+1) =
    b 0 + (∑ j ∈ Finset.range (m+1), term j) + b (m+1)*T (m+1)
  congr 2
  rw [Fin.sum_univ_castSucc]
  have row (j : Fin (m+1)) :
      (∑ l : Fin (m+2), (b l-b j.castSucc)*factor j.castSucc l) = term j := by
    have nextIndex (l : Fin (m+2)) : gate l.val ((j.castSucc.val : ℤ)+1) = if l=j.succ then 1 else 0 := by
      convert gate_fin l j.succ using 2; simp
    simp only [factor, nextIndex, ite_mul, mul_ite, zero_mul, one_mul, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  have exterior (l : Fin (m+2)) : factor last l = 0 := by
    have h : (l.val : ℤ) ≠ (last.val : ℤ)+1 := by dsimp [last]; omega
    simp [factor, gate, sub_eq_zero, h]
  simp_rw [row]
  change (∑ j : Fin (m+1), term j) + (∑ l : Fin (m+2), (b l-b last)*factor last l) = _
  simp [exterior, Fin.sum_univ_eq_sum_range term]

private theorem knot_le {n : ℕ} {r : ℕ → ℝ} (hr : ∀ i < n, r i < r (i+1))
    {i k : ℕ} (hik : i ≤ k) (hk : k ≤ n) : r i ≤ r k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (hr k (by omega)).le

private theorem saturated {n k : ℕ} {r b : ℕ → ℝ} {x : ℝ}
    (hr : ∀ i < n, r i < r (i+1)) (hk : k ≤ n) (hx : r k ≤ x) :
    b 0 + (∑ j ∈ Finset.range k, (b (j+1)-b j) *
      min 1 (max 0 ((x-r j)/(r (j+1)-r j)))) = b k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hr k (by omega)
    have hu : 1 ≤ (x-r k)/(r (k+1)-r k) := (one_le_div (sub_pos.mpr h)).2 (by linarith)
    rw [Finset.sum_range_succ, ← add_assoc, ih (by omega) (h.le.trans hx),
      min_eq_left (hu.trans (le_max_right ..)), mul_one]
    ring

theorem radialEnvelope_exterior {n : ℕ} {r b : ℕ → ℝ} {x : ℝ}
    (hr : ∀ i < n, r i < r (i+1)) (hx : r n ≤ x) :
    radialEnvelope n r b x = b n * (r n / x)^2 := by
  rw [radialEnvelope, saturated hr le_rfl hx, max_eq_right hx]
  ring

theorem radialEnvelope_shell {n j : ℕ} {r b : ℕ → ℝ} {x : ℝ}
    (hr : ∀ i < n, r i < r (i+1)) (hR : 0 < r n) (hj : j < n)
    (hlo : r j ≤ x) (hhi : x ≤ r (j+1)) :
    let t := (x-r j)/(r (j+1)-r j)
    radialEnvelope n r b x = (1-t)*b j + t*b (j+1) := by
  let u (i : ℕ) := min 1 (max 0 ((x-r i)/(r (i+1)-r i)))
  let t := (x-r j)/(r (j+1)-r j)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr (hr j hj).le)
  have ht' : t ≤ 1 := (div_le_one (sub_pos.mpr (hr j hj))).2 (by linarith)
  have active : u j = t := by
    change min 1 (max 0 t) = t
    rw [max_eq_right ht, min_eq_right ht']
  have doneSum (k : ℕ) (hk : j+1 ≤ k) (hn : k ≤ n) :
      b 0 + (∑ i ∈ Finset.range k, (b (i+1)-b i)*u i) = b j + (b (j+1)-b j)*t := by
    induction k, hk using Nat.le_induction with
    | base =>
      rw [Finset.sum_range_succ, ← add_assoc, active]
      exact congrArg (· + _) (saturated hr hj.le hlo)
    | succ k h ih =>
      have hxk := hhi.trans (knot_le hr h (by omega : k ≤ n))
      have q := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxk)
        (sub_nonneg.mpr (hr k (by omega)).le)
      have inactive : u k = 0 := by simp [u, max_eq_left q]
      rw [Finset.sum_range_succ, inactive, mul_zero, add_zero, ih (by omega)]
  have hxR := hhi.trans (knot_le hr hj le_rfl)
  change (b 0 + (∑ i ∈ Finset.range n, (b (i+1)-b i)*u i)) +
    b n * ((r n / max (r n) x)^2-1) = (1-t)*b j + t*b (j+1)
  rw [doneSum n hj le_rfl, max_eq_left hxR, div_self hR.ne']
  ring
/-- The envelope and power budget use the same two slices of the witness. The
secant premise is the pointwise check still to be obtained from the decoded field. -/
theorem gradientBudget_of_packed_checks (m p : ℕ) (hp : 2 ≤ p)
    (w : Slot Γ (Vec width)) (env : Tuple Tensor Γ) (knots heights : ℕ)
    (hk : knots+(m+2) ≤ width) (hb : heights+(m+2) ≤ width) (f : Space3 → Space3)
    {step bound : ℝ} (hs : 0 < step) (o : Coord []) :
    let r := packedEntry (env.get w) knots
    let b := packedEntry (env.get w) heights
    let rs := (slice (l := m+2) w knots).eval env
    let bs := (slice (l := m+2) w heights).eval env
    let tables : Tuple Tensor (Vec (m+2) :: Vec (m+2) :: Γ) := .cons bs (.cons rs env)
    let E := fun x : ℝ => (envelope m (.next .here) (.next (.next .here)) .here).eval
      (.cons (F := Tensor) (a := R0) (fun _ => x) tables) o
    r 0 = 0 → (∀ i < m+1, r i < r (i+1)) → (∀ i ≤ m+1, 0 ≤ b i) →
    (∀ x seed : Space3, ∀ ε : ℝ, 0 < ε →
      let h := displacement step seed
      0 < E ‖x‖ * ‖h‖ - ‖f (x+h)-f x‖ + ε) →
    (∀ ε : ℝ, 0 < ε → 0 < bound^p - (mass m p (.next .here) .here).eval tables o + ε) →
    (∫⁻ x, ENNReal.ofReal (‖fderiv ℝ f x‖^p)) ≤ ENNReal.ofReal (bound^p) := by
  intro r b rs bs tables E h0 hr nonneg secant budget
  have positive : 0 < r (m+1) := by
    have h := hr 0 (Nat.zero_lt_succ m)
    have h' := knot_le hr (by omega : 1 ≤ m+1) le_rfl
    linarith
  have evalE (x : ℝ) : E x = radialEnvelope (m+1) r b x := by
    apply envelope_eval
    · exact slice_packedEntry w env knots hk
    · exact slice_packedEntry w env heights hb
    · intro _; rfl
  have point (x seed : Space3) :
      let h := displacement step seed
      ‖f (x+h)-f x‖ ≤ radialEnvelope (m+1) r b ‖x‖ * ‖h‖ := by
    rw [← evalE]
    exact sub_nonneg.mp ((nonnegative_iff_positive_slack _).2 (secant x seed))
  have integral := gradientBudgetOfSecants p (m+1) hp r b h0 hr positive nonneg f hs
    (fun i hi x hlo hhi seed => by
      simpa only [radialEnvelope_shell hr positive hi hlo.le hhi] using point x seed)
    (fun x hx seed => by simpa only [radialEnvelope_exterior hr hx.le] using point x seed)
  apply integral.trans
  apply ENNReal.ofReal_le_ofReal
  rw [← mass_after_slices m p hp w env knots heights hk hb o]
  exact sub_nonneg.mp ((nonnegative_iff_positive_slack _).2 budget)

end
end AlpogeBuckmaster.Translation.ShiftEnclosure
