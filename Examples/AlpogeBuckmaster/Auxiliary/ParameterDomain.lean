import Certificate.Parameters
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.Parameters
open NumericalCertificates RealNode
noncomputable section

variable {k : ℕ}

private def coord : Fin k ≃ Coord [k] where
  toFun := vecCoord
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := by funext a; exact Fin.cases rfl (fun b => Fin.elim0 b) a

private theorem sum_coords {α : Type} [AddCommMonoid α] (f : Coord [k] → α) :
    ∑ i, f i = ∑ j : Fin k, f (vecCoord j) := (coord.sum_comp f).symm

private def gate (i j : Fin k) : ℝ :=
  ((if (i.val : ℤ) - j.val = 0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_eq (i j : Fin k) : gate i j = if i = j then 1 else 0 := by
  by_cases h : i = j
  · simp [gate,h]
  · simp [gate, sub_eq_zero, h, show i.val ≠ j.val from fun e => h (Fin.ext e)]

def energy (A : Finset (Fin k)) (s z : Fin k → ℝ) := ∑ i ∈ Aᶜ, (s i * z i)^2

def domain (A : Finset (Fin k)) (r s : Fin k → ℝ) (b : ℝ) : Set (Fin k → ℝ) :=
  {q | (∀ i ∈ A, |q i| ≤ r i) ∧ energy A s q ≤ b^2}

def projection (A : Finset (Fin k)) (r s : Fin k → ℝ) (b : ℝ) (z : Fin k → ℝ) (i : Fin k) :=
  if i ∈ A then max (-r i) (min (r i) (z i))
  else b / max b (Real.sqrt (energy A s z)) * z i

private def flag (A : Finset (Fin k)) (j : Fin k) : ℤ := if j ∈ A then 1 else 0

def arguments (A : Finset (Fin k)) (r s : Fin k → ℝ) (b : ℝ) (z : Fin k → ℝ) :
    Tuple Tensor [Flags k, Vec k, Vec k, R0, Vec k] :=
  .cons (fun (i : Coord [k]) => flag A (i 0))
    (.cons (fun i => r (i 0)) (.cons (fun i => s (i 0))
      (.cons (fun _ => b) (.cons (fun i => z (i 0)) .nil))))

private def mx (a b : ℝ) := (a+b+Real.sqrt ((a-b)^2))/((2:ℤ):ℝ)
private def mn (a b : ℝ) := (a+b-Real.sqrt ((a-b)^2))/((2:ℤ):ℝ)

private theorem mx_eq (a b : ℝ) : mx a b = max a b := by
  unfold mx
  rw [Real.sqrt_sq_eq_abs]
  norm_num only [Int.cast_ofNat]
  rcases le_total a b with h|h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

private theorem mn_eq (a b : ℝ) : mn a b = min a b := by
  unfold mn
  rw [Real.sqrt_sq_eq_abs]
  norm_num only [Int.cast_ofNat]
  rcases le_total a b with h|h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

private def stiff (A : Finset (Fin k)) (i : Fin k) : ℝ :=
  ((if (if i ∈ A then 1 else 0 : ℤ) = 0 then 1 else 0 : ℤ) : ℝ)

private def normSum (A : Finset (Fin k)) (s z : Fin k → ℝ) : ℝ :=
  ∑ i : Coord [k], ∑ j : Coord [k], ∑ l : Coord [k],
    stiff A (i 0) * (s (j 0) * z (l 0))^2 * gate (i 0) (j 0) * gate (i 0) (l 0)

private theorem normSum_eq (A : Finset (Fin k)) (s z : Fin k → ℝ) :
    normSum A s z = energy A s z := by
  unfold normSum
  simp_rw [sum_coords]
  simp [vecCoord, gate_eq, mul_ite]
  unfold energy
  rw [← Finset.sum_subset (Finset.subset_univ Aᶜ) (f := fun i => stiff A i * (s i * z i)^2)]
  · apply Finset.sum_congr rfl
    intro i hi
    simp [stiff, Finset.mem_compl.mp hi]
  · intro i _ hi
    simp [stiff, show i ∈ A by simpa using hi]

private theorem evalNorm (env : Tuple Tensor Γ) (a : Slot Γ (Flags k)) (ss zz : Slot Γ (Vec k))
    (A : Finset (Fin k)) (s z : Fin k → ℝ)
    (ha : env.get a = fun i => flag A (i 0))
    (hs : env.get ss = fun i => s (i 0)) (hz : env.get zz = fun i => z (i 0)) (o : Coord []) :
    (projectNorm a ss zz).eval env o = energy A s z := by
  change (∑ i : Coord [k], ∑ j : Coord [k], ∑ l : Coord [k],
    ((if env.get a i = 0 then 1 else 0 : ℤ) : ℝ) *
      (env.get ss j * env.get zz l)^2 * gate (i 0) (j 0) * gate (i 0) (l 0)) = _
  rw [ha,hs,hz]
  exact normSum_eq A s z

private theorem evalShrink (env : Tuple Tensor Γ) (rr nn : Slot Γ R0) (r n : ℝ)
    (hr : env.get rr = fun _ => r) (hn : env.get nn = fun _ => n) (o : Coord []) :
    (projectShrink rr nn).eval env o = r / max r (Real.sqrt n) := by
  change (∑ i : Coord [], ∑ j : Coord [], env.get rr i /
    mx (env.get rr i) (Real.sqrt (env.get nn j))) = _
  simp [hr,hn,Coord,mx_eq]

private theorem evalPoint (env : Tuple Tensor Γ) (aa : Slot Γ (Flags k))
    (rr zz : Slot Γ (Vec k)) (tt : Slot Γ R0) (A : Finset (Fin k)) (r z : Fin k → ℝ) (t : ℝ)
    (ha : env.get aa = fun i => flag A (i 0))
    (hr : env.get rr = fun i => r (i 0)) (hz : env.get zz = fun i => z (i 0))
    (ht : env.get tt = fun _ => t) (u : Fin k) :
    (projectPoint aa rr zz tt).eval env (vecCoord u) =
      if u ∈ A then max (-r u) (min (r u) (z u)) else t * z u := by
  let f := fun i => ((if env.get aa i = 0 then 1 else 0 : ℤ) : ℝ)
  change (∑ i : Coord [k], ∑ j : Coord [k], ∑ l : Coord [k], ∑ v : Coord [],
    ((((1:ℤ):ℝ) - f i) * mx (-env.get rr j) (mn (env.get rr j) (env.get zz l)) +
      f i * (env.get tt v * env.get zz l)) * gate u (i 0) * gate u (j 0) * gate u (l 0)) = _
  simp_rw [sum_coords]
  by_cases h : u ∈ A <;> simp [vecCoord,gate_eq,mul_ite, Finset.sum_ite_irrel,Coord,
    ha,hr,hz,ht,f,h,flag,mx_eq,mn_eq]

theorem project_eval (A : Finset (Fin k)) (r s : Fin k → ℝ) (b : ℝ) (z : Fin k → ℝ) (u : Fin k) :
    ((project k).eval (arguments A r s b z)).get .here (vecCoord u) = projection A r s b z u := by
  let xs := arguments A r s b z
  let e := (projectNorm .here (.next (.next .here)) (.next (.next (.next (.next .here))))).eval xs
  have he : e = fun _ => energy A s z := funext (evalNorm xs _ _ _ A s z rfl rfl rfl)
  let ys := Tuple.cons e xs
  let t := (projectShrink (.next (.next (.next (.next .here)))) .here).eval ys
  have ht : t = fun _ => b / max b (Real.sqrt (energy A s z)) :=
    funext (evalShrink ys _ _ b _ rfl he)
  exact evalPoint (.cons t ys) (.next (.next .here)) (.next (.next (.next .here)))
    (.next (.next (.next (.next (.next (.next .here)))))) .here A r z _ rfl rfl rfl ht u

theorem projection_fixed (A : Finset (Fin k)) (r s : Fin k → ℝ) {b : ℝ}
    (hb : 0 ≤ b) (hs : ∀ i ∉ A, s i ≠ 0) {q : Fin k → ℝ} (hq : q ∈ domain A r s b) :
    projection A r s b q = q := by
  obtain ⟨hbox, hball⟩ := hq
  have hnorm : Real.sqrt (energy A s q) ≤ b := (Real.sqrt_le_iff).2 ⟨hb,hball⟩
  funext i
  by_cases h : i ∈ A
  · obtain ⟨hlo,hhi⟩ := abs_le.mp (hbox i h)
    simp [projection, h, min_eq_right hhi, max_eq_right hlo]
  · by_cases hzero : b = 0
    · have hterm := Finset.single_le_sum (f := fun j => (s j * q j)^2)
          (fun j _ => sq_nonneg _) (Finset.mem_compl.mpr h)
      change (s i * q i)^2 ≤ energy A s q at hterm
      have hz : s i * q i = 0 := by subst b; nlinarith
      have hqi := (mul_eq_zero.mp hz).resolve_left (hs i h)
      simp [projection,h,hqi]
    · simp [projection, h, max_eq_left hnorm, div_self hzero]

theorem projection_mem (A : Finset (Fin k)) (r s : Fin k → ℝ) {b : ℝ}
    (hb : 0 ≤ b) (hr : ∀ i ∈ A, 0 ≤ r i) (z : Fin k → ℝ) :
    projection A r s b z ∈ domain A r s b := by
  constructor
  · intro i hi
    rw [projection, ite_eq_left hi, abs_le]
    exact ⟨le_max_left .., max_le (by linarith [hr i hi]) (min_le_left ..)⟩
  · let t := b / max b (Real.sqrt (energy A s z))
    have he : 0 ≤ energy A s z := Finset.sum_nonneg fun i _ => sq_nonneg _
    have ht : 0 ≤ t := div_nonneg hb (le_trans hb (le_max_left ..))
    have bound : t * Real.sqrt (energy A s z) ≤ b := by
      calc
        _ ≤ t * max b (Real.sqrt (energy A s z)) := mul_le_mul_of_nonneg_left (le_max_right ..) ht
        _ ≤ b := by
          by_cases hd : max b (Real.sqrt (energy A s z)) = 0
          · simp [t, hd, hb]
          · simp [t, hd]
    have eq : energy A s (projection A r s b z) = t^2 * energy A s z := by
      unfold energy
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [projection, ite_eq_right (Finset.mem_compl.mp hi)]
      dsimp [t, energy]
      ring
    rw [eq]
    have hh := mul_self_le_mul_self (mul_nonneg ht (Real.sqrt_nonneg _)) bound
    nlinarith only [hh, Real.sq_sqrt he, mul_self_nonneg t,
      show (t * Real.sqrt (energy A s z))^2 = t^2 * energy A s z by rw [mul_pow, Real.sq_sqrt he]]

/-- Exact image of the executable tensor map, including the zero-radius case. -/
theorem range_project (A : Finset (Fin k)) (r s : Fin k → ℝ) {b : ℝ}
    (hb : 0 ≤ b) (hr : ∀ i ∈ A, 0 ≤ r i) (hs : ∀ i ∉ A, s i ≠ 0) :
    Set.range (fun z i => ((project k).eval (arguments A r s b z)).get .here (vecCoord i)) =
      domain A r s b := by
  simp_rw [project_eval]
  ext q
  exact ⟨fun ⟨z,h⟩ => h ▸ projection_mem A r s hb hr z,
    fun hq => ⟨q, projection_fixed A r s hb hs hq⟩⟩

end
end AlpogeBuckmaster.Translation.Parameters
