import Certificate.TreeRowReasonSplit
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.TreeRowReason
open NumericalCertificates RealNode
open ComplexNode (CMat CVec)
noncomputable section

private theorem scalarSum {V : Type*} [AddCommMonoid V] (a : V) : (∑ _ : Coord [], a) = a := by simp [Coord]

def scalar (a : ℝ) : Tensor R0 := fun _ => a

theorem tileWidth_eval (lo hi : ℝ) (o : Coord []) :
    (tileWidth.eval (.cons (scalar lo) (.cons (scalar hi) .nil))).get .here o = hi - lo := by
  change hi - lo + 0 + 0 = _
  simp

theorem tileJoin_eval (a b ε : ℝ) (o : Coord []) :
    (tileJoin.eval (.cons (scalar a) (.cons (scalar b) (.cons (scalar ε) .nil)))).get .here o = ε - |a - b| := by
  change ε - Real.sqrt ((a-b)^2) + 0 + 0 + 0 = _
  simp [Real.sqrt_sq_eq_abs]

def TileJoinChecks (a b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    0 < (tileJoin.eval (.cons (scalar a) (.cons (scalar b) (.cons (scalar ε) .nil)))).get
      .here (fun i => Fin.elim0 i)

theorem TileJoinChecks.equal {a b : ℝ} (checks : TileJoinChecks a b) : a = b := by
  by_contra h
  have impossible := checks |a-b| (abs_pos.mpr (sub_ne_zero.mpr h))
  simp [tileJoin_eval] at impossible

def TileNonzeroCheck (a : ℝ) : Prop :=
  0 < (tileSquare.eval (.cons (scalar a) .nil)).get .here (fun i => Fin.elim0 i)

theorem TileNonzeroCheck.ne_zero {a : ℝ} (check : TileNonzeroCheck a) : a ≠ 0 := by
  intro eq
  subst a
  change 0 < (0 : ℝ) * 0 + 0 at check
  simp at check

private def intGate (x y : ℤ) : ℝ := ((if x-y=0 then 1 else 0 : ℤ) : ℝ)

private theorem intGate_eq (x y : ℤ) : intGate x y = if x = y then 1 else 0 := by
  by_cases h : x=y <;> simp [intGate, sub_eq_zero, h]

private abbrev gateR (i j : Fin n) : ℝ := intGate i.val j.val
private abbrev gateC (i j : Fin n) : ℂ := (gateR i j : ℂ)

private theorem gateR_eq (i j : Fin n) : gateR i j = if i = j then 1 else 0 := by
  simp [gateR, intGate_eq, Fin.ext_iff.symm]

private theorem gateC_eq (i j : Fin n) : gateC i j = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [gateC, gateR_eq, h]

theorem partMap_eval (conjugate : Bool) (re im : ℤ) (a : Fin vars) :
    ((partMap vars conjugate re im).eval .nil).get .here (vecCoord a) =
      ⟨if (a.val : ℤ) = re then 1 else 0,
        (if conjugate then -1 else 1) * (if (a.val : ℤ) = im then 1 else 0)⟩ := by
  change Complex.mk (intGate a.val re) (((if conjugate then -1 else 1 : ℤ) : ℝ) * intGate a.val im) = _
  cases conjugate <;> simp [intGate_eq]

theorem radialTileFlux_eval (lo hi : Tensor (CVec vars)) (level a : ℝ) (i : Fin vars) :
    ((radialTileFlux vars).eval (.cons lo (.cons hi (.cons (scalar level) (.cons (scalar a) .nil))))).get
      .here (vecCoord i) = ((-(a/level) : ℝ) : ℂ) * (hi (vecCoord i) - lo (vecCoord i)) := by
  change (∑ u : Coord [vars], ∑ v : Coord [vars], ∑ _ : Coord [], ∑ _ : Coord [],
    ((-(a/level) : ℝ) : ℂ) * (hi v - lo u) * gateC i (u 0) * gateC i (v 0)) = _
  simp only [scalarSum]
  simp_rw [sumVector]
  change (∑ j : Fin vars, ∑ k : Fin vars,
    ((-(a/level) : ℝ) : ℂ) * (hi (vecCoord k) - lo (vecCoord j)) * gateC i j * gateC i k) = _
  simp [gateC_eq, mul_ite]

theorem horizontalTileFlux_eval (lo hi first : Tensor (CVec vars)) (a b c : ℝ) (i : Fin vars) :
    ((horizontalTileFlux vars).eval (.cons lo (.cons hi (.cons first (.cons (scalar a) (.cons (scalar b)
      (.cons (scalar c) .nil))))))).get .here (vecCoord i) =
      ((a/b : ℝ) : ℂ) * (first (vecCoord i) - (c : ℂ) * (hi (vecCoord i) - lo (vecCoord i))) := by
  change (∑ u : Coord [vars], ∑ v : Coord [vars], ∑ w : Coord [vars], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    ((a/b : ℝ) : ℂ) * (first w - (c : ℂ) * (hi v - lo u)) * gateC i (u 0) * gateC i (v 0) * gateC i (w 0)) = _
  simp only [scalarSum]
  simp_rw [sumVector]
  change (∑ j : Fin vars, ∑ k : Fin vars, ∑ l : Fin vars,
    ((a/b : ℝ) : ℂ) * (first (vecCoord l) - (c : ℂ) * (hi (vecCoord k) - lo (vecCoord j))) *
      gateC i j * gateC i k * gateC i l) = _
  simp [gateC_eq, mul_ite]

private def fluxPart (useFlux : Bool) (i : Fin terms) (a b : ℂ) : ℂ :=
  a + (((if useFlux then 1 else 0 : ℤ) : ℝ) : ℂ) * (intGate i.val 0 : ℂ) * (b-a)

private theorem fluxPart_eq (useFlux : Bool) (i : Fin terms) (a b : ℂ) :
    fluxPart useFlux i a b = if useFlux = true ∧ i.val = 0 then b else a := by
  cases useFlux <;> by_cases h : i.val = 0 <;> simp [fluxPart, intGate_eq, h]

theorem tileTerms_eval (coef : Tensor (Vec terms)) (part : Tensor (CMat terms vars)) (special : Tensor (CVec vars))
    (flux : Bool) (a : Fin vars) :
    ((tileTerms terms vars flux).eval (.cons coef (.cons part (.cons special .nil)))).get .here (vecCoord a) =
      ∑ i : Fin terms, (coef (vecCoord i) : ℂ) *
        (if flux = true ∧ i.val = 0 then special (vecCoord a) else part (pairCoord i a)) := by
  change (∑ u : Coord [terms], ∑ v : Coord [terms,vars], ∑ w : Coord [vars],
    (coef u : ℂ) * fluxPart flux (u 0) (part v) (special w) *
      gateC (u 0) (v 0) * gateC a (v 1) * gateC a (w 0)) = _
  simp_rw [sumVector, sumMatrix]
  change (∑ i : Fin terms, ∑ j : Fin terms, ∑ b : Fin vars, ∑ c : Fin vars,
    (coef (vecCoord i) : ℂ) * fluxPart flux i (part (pairCoord j b)) (special (vecCoord c)) *
      gateC i j * gateC a b * gateC a c) = _
  simp [gateC_eq, mul_ite, fluxPart_eq]

private def tileTotal (tile : Tensor (CMat count vars)) (o : Coord [vars]) : ℂ :=
  ∑ u : Coord [count,vars], tile u * gateC (o 0) (u 1)

private theorem tileTotal_eval (tile : Tensor (CMat count vars)) (a : Fin vars) :
    tileTotal tile (vecCoord a) = ∑ j : Fin count, tile (pairCoord j a) := by
  unfold tileTotal
  rw [sumMatrix]
  change (∑ j : Fin count, ∑ b : Fin vars, tile (pairCoord j b) * gateC a b) = _
  simp [gateC_eq, mul_ite]

theorem sumTiles_eval (tile : Tensor (CMat count vars)) (sign : ℝ) (a : Fin vars) :
    ((sumTiles count vars).eval (.cons tile (.cons (scalar sign) .nil))).get .here (vecCoord a) =
      (sign : ℂ) * ∑ j, tile (pairCoord j a) := by
  change (∑ u : Coord [vars], ∑ _ : Coord [], (sign : ℂ) * tileTotal tile u * gateC a (u 0)) = _
  simp only [scalarSum]
  rw [sumVector]
  change (∑ b : Fin vars, (sign : ℂ) * tileTotal tile (vecCoord b) * gateC a b) = _
  simp [gateC_eq, mul_ite, tileTotal_eval]

end
end AlpogeBuckmaster.Translation.TreeRowReason
