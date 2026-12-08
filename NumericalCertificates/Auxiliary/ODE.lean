import NumericalCertificates.DSL
import NumericalCertificates.Real
import NumericalCertificates.Auxiliary.Compose
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

set_option autoImplicit false

/-! Interval containment for a sum of real terms, as used in ODE Taylor bounds. -/

namespace NumericalCertificates.Auxiliary.ODE

open NumericalCertificates

private abbrev R0 : TensorTy := ⟨.real, []⟩
private abbrev C0 : TensorTy := ⟨.complex, []⟩
private abbrev RV (n : Nat) : TensorTy := ⟨.real, [n]⟩

/-- Each complex entry stores two real numbers, the lower and upper endpoints.
The last entry is the prescribed enclosure for their sum. -/
abbrev ODEWitnessTy (n : Nat) : TensorTy := ⟨.complex, [n + 2]⟩

/-- One angle for each summand, and one strictly positive slack. -/
abbrev ODETests (n : Nat) : List TensorTy := [RV (n + 1), R0]

/-- Independently range a term over its closed interval. Sine attains both endpoints,
so zero-width intervals and exact boundary values are allowed. -/
private def intervalTerm {V : Kind → Type} (ends : Expr V .complex) (θ : Expr V .real) :
    Expr V .real :=
  ends.re + (ends.im - ends.re) * (1 + Expr.sin θ) / 2

private def odeAccum (n : Nat) : TensorMap (ODEWitnessTy n :: ODETests n) [R0, C0, R0] :=
  tensorMap [w, angles, eps] =>
    letTensor y : R0 := ∑ᵀ over [w[i] as ends, angles[i] as θ] => intervalTerm ends θ;
    letTensor b : C0 := ∑ᵀ over [w[i] as ends] => ends * δ[i, (Expr.integer (n + 1 : Nat))];
    yieldTensors [y, b, eps]

private def odeLower : TensorMap [R0, C0, R0] [R0] :=
  tensorMap [y, b, eps] =>
    letTensor lower : R0 := ∑ᵀ over [eps, y, b] => eps + (y - b.re);
    yieldTensors [lower]

private def odeUpper : TensorMap [R0, C0, R0] [R0] :=
  tensorMap [y, b, eps] =>
    letTensor upper : R0 := ∑ᵀ over [eps, y, b] => eps + (b.im - y);
    yieldTensors [upper]

private def odeFaces : TensorMap [R0, C0, R0] [R0, R0] :=
  TensorMap.pairMaps odeLower odeUpper

/-- Check that the interval sum lies in the prescribed enclosure.
The two enclosure bounds must hold at every positive slack. -/
def odeCertificate (n : Nat) : Certificate (ODEWitnessTy n) (ODETests n) where
  premise := ⟨[[]], tensorMap [_w, _angles, eps] => yieldTensors [eps]⟩
  conclusion := ⟨[[], []], TensorMap.pipeMaps (odeAccum n) odeFaces⟩

noncomputable section

/-- Fix one witness, so the implication cannot choose a different endpoint enclosure. -/
def odeWitness (n : Nat) (terms : Fin (n + 1) → ℂ) (output : ℂ) :
    Tensor (ODEWitnessTy n) :=
  fun i => Fin.lastCases output terms (i 0)

def odeHolds (n : Nat) (terms : Fin (n + 1) → ℂ) (output : ℂ) : Prop :=
  let c := odeCertificate n
  let w := odeWitness n terms output
  ∀ x : Tuple Tensor (ODETests n), c.premise.Mem w x → c.conclusion.Mem w x

theorem odeValid_of_holds {n : Nat} {terms : Fin (n + 1) → ℂ} {output : ℂ}
    (h : odeHolds n terms output) : (odeCertificate n).Valid :=
  ⟨odeWitness n terms output, h⟩

private def scalarCoord : Coord [] := fun i => Fin.elim0 i

private theorem scalar_coord_eq (i : Coord []) : i = scalarCoord :=
  funext (fun j => Fin.elim0 j)

private theorem scalar_sum_apply [Fintype (Coord [])] (f : Coord [] → ℝ) :
    (∑ i, f i) = f scalarCoord := by
  rw [Finset.sum_eq_single scalarCoord]
  · intro i _ h
    exact (h (scalar_coord_eq i)).elim
  · simp

private def vectorCoord {n : Nat} (i : Fin n) : Coord [n] :=
  Fin.cases i (fun j => Fin.elim0 j)

private theorem sumCoordinate {n : Nat} {M : Type} [AddCommMonoid M] (f : Coord [n] → M) :
    ∑ i, f i = ∑ j : Fin n, f (vectorCoord j) := by
  let e : Fin n ≃ Coord [n] :=
    ⟨vectorCoord, (· 0), fun _ => rfl, fun _ => funext (Fin.cases rfl (fun j => Fin.elim0 j))⟩
  exact (e.sum_comp f).symm

private def intervalValue (z : ℂ) (θ : ℝ) : ℝ :=
  z.re + (z.im - z.re) * (((1 : ℤ) : ℝ) + Real.sin θ) / ((2 : ℤ) : ℝ)

private def testValues {n : Nat} (x : Fin (n + 1) → ℝ) (eps : ℝ) :
    Tuple Tensor (ODETests n) :=
  .cons (fun j => x (j 0)) (.cons (fun _ => eps) .nil)

private theorem every_test {n : Nat} (x : Tuple Tensor (ODETests n)) :
    ∃ (θ : Fin (n + 1) → ℝ) (eps : ℝ), x = testValues θ eps := by
  cases x with
  | cons angles rest =>
    cases rest with
    | cons slack rest =>
      cases rest
      refine ⟨fun i => angles (vectorCoord i), slack scalarCoord, ?_⟩
      unfold testValues
      have h : (fun j : Coord [n + 1] => angles (vectorCoord (j 0))) = angles := by
        funext j
        congr 1
        exact funext (Fin.cases rfl (fun i => Fin.elim0 i))
      have he : (fun _ : Coord [] => slack scalarCoord) = slack := by
        funext j
        rw [scalar_coord_eq j]
      rw [h, he]

private theorem odePremise_eval (n : Nat) (terms : Fin (n + 1) → ℂ) (b : ℂ)
    (θ : Fin (n + 1) → ℝ) (eps : ℝ) :
    (odeCertificate n).premise.Mem (odeWitness n terms b) (testValues θ eps) ↔ 0 < eps := by
  change ((∀ _ : Coord [], 0 < eps) ∧ True) ↔ _
  exact ⟨fun h => h.1 scalarCoord, fun h => ⟨fun _ => h, trivial⟩⟩

private theorem scalar_eta (x : Tuple Tensor [R0]) : x = .cons (x.get .here) .nil := by
  cases x with
  | cons _ rest => cases rest; rfl

private theorem odeFaces_eval (y : ℝ) (b : ℂ) (eps : ℝ) :
    allPositive [[], []] (odeFaces.eval (.cons (fun _ => y) (.cons (fun _ => b) (.cons (fun _ => eps) .nil)))) ↔
      0 < eps + (y - b.re) ∧ 0 < eps + (b.im - y) := by
  let input : Tuple Tensor [R0, C0, R0] :=
    .cons (fun _ => y) (.cons (fun _ => b) (.cons (fun _ => eps) .nil))
  have hlo (i : Coord []) : (odeLower.eval input).get .here i = eps + (y - b.re) := by
    change (∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], _) = _
    simp only [scalar_sum_apply]
    rfl
  have hhi (i : Coord []) : (odeUpper.eval input).get .here i = eps + (b.im - y) := by
    change (∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], _) = _
    simp only [scalar_sum_apply]
    rfl
  change allPositive [[], []] ((TensorMap.pairMaps odeLower odeUpper).eval input) ↔ _
  rw [TensorMap.pairMaps_eval, scalar_eta (odeLower.eval input), scalar_eta (odeUpper.eval input)]
  simp only [Tuple.append, allPositive, hlo, hhi, and_true]
  exact ⟨fun h => ⟨h.1 scalarCoord, h.2 scalarCoord⟩, fun h => ⟨fun _ => h.1, fun _ => h.2⟩⟩

private theorem odeConclusion_eval (n : Nat) (terms : Fin (n + 1) → ℂ) (b : ℂ)
    (θ : Fin (n + 1) → ℝ) (eps : ℝ) :
    (odeCertificate n).conclusion.Mem (odeWitness n terms b) (testValues θ eps) ↔
      let y := ∑ i, intervalValue (terms i) (θ i)
      0 < eps + (y - b.re) ∧ 0 < eps + (b.im - y) := by
  let w : Fin (n + 2) → ℂ := fun i => Fin.lastCases b terms i
  let u := ∑ i : Coord [n + 2], ∑ j : Coord [n + 1],
    intervalValue (w (i 0)) (θ (j 0)) *
      ((if ((i 0).val : ℤ) - (j 0).val = 0 then 1 else 0 : ℤ) : ℝ)
  let v := ∑ i : Coord [n + 2], w (i 0) *
    (((if ((i 0).val : ℤ) - ((n : ℤ) + 1) = 0 then 1 else 0 : ℤ) : ℝ) : ℂ)
  have hu : u = ∑ j, intervalValue (terms j) (θ j) := by
    dsimp only [u]
    simp_rw [sumCoordinate]
    change (∑ i : Fin (n + 2), ∑ j : Fin (n + 1),
      intervalValue (w i) (θ j) * ((if (i.val : ℤ) - j.val = 0 then 1 else 0 : ℤ) : ℝ)) = _
    rw [Fin.sum_univ_castSucc]
    have mask (i j : Fin (n + 1)) :
        ((if (i.val : ℤ) - j.val = 0 then 1 else 0 : ℤ) : ℝ) =
          if i = j then 1 else 0 := by
      by_cases h : i = j <;> simp [h, sub_eq_zero, Fin.val_inj]
    have miss (j : Fin (n + 1)) : (n + 1 : ℤ) - j.val ≠ 0 := by omega
    simp [w, mask, miss, mul_ite, Nat.cast_add]
  have hv : v = b := by
    dsimp only [v]
    rw [sumCoordinate, Fin.sum_univ_castSucc]
    have miss (i : Fin (n + 1)) : (i.val : ℤ) - ((n : ℤ) + 1) ≠ 0 := by omega
    simp [w, vectorCoord, miss]
  have he : (odeAccum n).eval (.cons (odeWitness n terms b) (testValues θ eps)) =
      .cons (fun _ => u) (.cons (fun _ => v) (.cons (fun _ => eps) .nil)) := rfl
  change allPositive [[], []] ((TensorMap.pipeMaps (odeAccum n) odeFaces).eval _) ↔ _
  rw [TensorMap.pipeMaps_eval, he, odeFaces_eval, hu, hv]

private theorem intervalValue_mem {z : ℂ} (h : z.re ≤ z.im) (θ : ℝ) :
    z.re ≤ intervalValue z θ ∧ intervalValue z θ ≤ z.im := by
  have ha := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1 + Real.sin θ by linarith [Real.neg_one_le_sin θ])
  have hb := mul_le_mul_of_nonneg_left (show 1 + Real.sin θ ≤ 2 by linarith [Real.sin_le_one θ])
    (sub_nonneg.mpr h)
  exact ⟨by unfold intervalValue; linarith, by unfold intervalValue; linarith⟩

private theorem intervalValue_surj {z : ℂ} {x : ℝ} (hl : z.re ≤ x) (hu : x ≤ z.im) :
    ∃ θ, intervalValue z θ = x := by
  by_cases h : z.re = z.im
  · have hx : z.re = x := le_antisymm hl (hu.trans h.symm.le)
    exact ⟨0, by simp [intervalValue, ← h, hx]⟩
  · have hpos : 0 < z.im - z.re := sub_pos.mpr (lt_of_le_of_ne (hl.trans hu) h)
    let t := (2 * (x - z.re)) / (z.im - z.re) - 1
    have htl : -1 ≤ t := by
      have he := div_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (sub_nonneg.mpr hl)) hpos.le
      dsimp [t]
      linarith
    have htu : t ≤ 1 := by
      have he : 2 * (x - z.re) / (z.im - z.re) ≤ 2 :=
        (div_le_iff₀ hpos).2 (by linarith)
      dsimp [t]
      linarith
    refine ⟨Real.arcsin t, ?_⟩
    rw [intervalValue, Real.sin_arcsin htl htu]
    dsimp [t]
    field_simp
    ring

/-- The specified witness certifies inclusion for every independent choice of
weighted terms from the input intervals. Closed faces follow from all positive slacks. -/
theorem odeHolds_iff (n : Nat) (terms : Fin (n + 1) → ℂ) (output : ℂ)
    (hterms : ∀ i, (terms i).re ≤ (terms i).im) :
    odeHolds n terms output ↔ ∀ x : Fin (n + 1) → ℝ,
      (∀ i, (terms i).re ≤ x i ∧ x i ≤ (terms i).im) →
      output.re ≤ (∑ i, x i) ∧ (∑ i, x i) ≤ output.im := by
  constructor
  · intro h x hx
    choose θ hθ using fun i => intervalValue_surj (hx i).1 (hx i).2
    have ht (eps : ℝ) (he : 0 < eps) :=
      (odeConclusion_eval n terms output θ eps).mp
        (h (testValues θ eps) ((odePremise_eval n terms output θ eps).2 he))
    simp only [hθ] at ht
    constructor
    · by_contra! hbad
      have hh := (ht (output.re - (∑ i, x i)) (sub_pos.mpr hbad)).1
      linarith
    · by_contra! hbad
      have hh := (ht ((∑ i, x i) - output.im) (sub_pos.mpr hbad)).2
      linarith
  · intro h x hx
    obtain ⟨θ, eps, rfl⟩ := every_test x
    have he := (odePremise_eval n terms output θ eps).mp hx
    have hr := h (fun i => intervalValue (terms i) (θ i)) (fun i => intervalValue_mem (hterms i) _)
    exact (odeConclusion_eval n terms output θ eps).2 ⟨by linarith [hr.1], by linarith [hr.2]⟩


/-- Two exact corner comparisons suffice to check the entire real-valued test family. -/
theorem odeHolds_iff_corners (n : Nat) (terms : Fin (n + 1) → ℂ) (output : ℂ)
    (hterms : ∀ i, (terms i).re ≤ (terms i).im) :
    odeHolds n terms output ↔
      output.re ≤ (∑ i, (terms i).re) ∧ (∑ i, (terms i).im) ≤ output.im := by
  rw [odeHolds_iff n terms output hterms]
  constructor
  · intro h
    exact ⟨(h (fun i => (terms i).re) (fun i => ⟨le_rfl, hterms i⟩)).1,
      (h (fun i => (terms i).im) (fun i => ⟨hterms i, le_rfl⟩)).2⟩
  · intro h x hx
    exact ⟨h.1.trans (Finset.sum_le_sum fun i _ => (hx i).1),
      (Finset.sum_le_sum fun i _ => (hx i).2).trans h.2⟩


end
end NumericalCertificates.Auxiliary.ODE
