import Certificate.TreeGaugeKernel
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.TreeGauge
open NumericalCertificates RealNode ComplexNode
noncomputable section

private def gateR (i j : Fin n) : ℝ := ((if (i.val : ℤ) - j.val = 0 then 1 else 0 : ℤ) : ℝ)

private def gateC (i j : Fin n) : ℂ := (gateR i j : ℂ)

private theorem gateR_eq (i j : Fin n) : gateR i j = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [gateR, sub_eq_zero, Fin.ext_iff.symm, h]

private theorem gateC_eq (i j : Fin n) : gateC i j = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [gateC, gateR_eq, h]

def productValue (a : Tensor (CMat m n)) (b : Tensor (CMat n p)) : Tensor (CMat m p) :=
  ((complexProduct m n p).eval (.cons a (.cons b .nil))).get .here

theorem productValue_at (a : Tensor (CMat m n)) (b : Tensor (CMat n p)) (i : Fin m) (j : Fin p) :
    productValue a b (pairCoord i j) = ∑ k : Fin n, a (pairCoord i k) * b (pairCoord k j) := by
  change (∑ u : Coord [m,n], ∑ v : Coord [n,p],
    a u * b v * gateC i (u 0) * gateC (u 1) (v 0) * gateC j (v 1)) = _
  simp_rw [sumMatrix]
  change (∑ x : Fin m, ∑ y : Fin n, ∑ z : Fin n, ∑ w : Fin p,
    a (pairCoord x y) * b (pairCoord z w) * gateC i x * gateC y z * gateC j w) = _
  simp [gateC_eq, mul_ite]

def adjointValue (a : Tensor (CMat n n)) : Tensor (CMat n n) :=
  ((adjoint n).eval (.cons a .nil)).get .here

theorem adjointValue_at (a : Tensor (CMat n n)) (i j : Fin n) :
    adjointValue a (pairCoord i j) = star (a (pairCoord j i)) := by
  change (∑ u : Coord [n,n], (⟨(a u).re, -(a u).im⟩ : ℂ) *
    gateC j (u 0) * gateC i (u 1)) = _
  rw [sumMatrix]
  change (∑ x : Fin n, ∑ y : Fin n, star (a (pairCoord x y)) * gateC j x * gateC i y) = _
  simp [gateC_eq, mul_ite]

def EntriesVanish (a : Tensor (CMat m n)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ o, 0 < ((zeroEntries m n).eval (.cons a (.cons (fun _ => ε) .nil))).get .here o

theorem EntriesVanish.at {a : Tensor (CMat m n)} (h : EntriesVanish a) (i : Fin m) (j : Fin n) :
    a (pairCoord i j) = 0 := by
  have hnorm : Complex.normSq (a (pairCoord i j)) = 0 := by
    by_contra hne
    let ε := Complex.normSq (a (pairCoord i j))
    have hz := h ε (lt_of_le_of_ne (Complex.normSq_nonneg _) (fun he => hne he.symm)) (pairCoord i j)
    change 0 < ∑ u : Coord [m,n], ∑ _v : Coord [],
      (ε - Complex.normSq (a u)) * gateR i (u 0) * gateR j (u 1) at hz
    rw [sumMatrix] at hz
    change (0 : ℝ) < ∑ x : Fin m, ∑ y : Fin n, ∑ _v : Coord [],
      (ε - Complex.normSq (a (pairCoord x y))) * gateR i x * gateR j y at hz
    simp [gateR_eq, mul_ite, ε] at hz
  exact Complex.normSq_eq_zero.mp hnorm

def partValue (flags : Tensor (Flags m)) (a b : Tensor (CMat m n)) : Tensor (CMat m n) :=
  ((partDirections m n).eval (.cons flags (.cons a (.cons b .nil)))).get .here

theorem partValue_at (flags : Tensor (Flags m)) (a b : Tensor (CMat m n)) (i : Fin m) (j : Fin n) :
    partValue flags a b (pairCoord i j) =
      if flags (vecCoord i) = 0 then (a (pairCoord i j) + b (pairCoord i j)) / 2
      else (a (pairCoord i j) - b (pairCoord i j)) / (2 * Complex.I) := by
  let part (flag : ℤ) (z w : ℂ) :=
    let gate : ℂ := (((if flag - 0 = 0 then 1 else 0 : ℤ) : ℝ) : ℂ)
    gate * ((z + w) / 2) + (1 - gate) * ((z - w) / (2 * Complex.I))
  change (∑ u : Coord [m], ∑ v : Coord [m,n], ∑ w : Coord [m,n],
    part (flags u) (a v) (b w) * gateC i (u 0) * gateC i (v 0) * gateC j (v 1) *
      gateC i (w 0) * gateC j (w 1)) = _
  simp_rw [sumVector, sumMatrix]
  change (∑ r : Fin m, ∑ s : Fin m, ∑ c : Fin n, ∑ t : Fin m, ∑ d : Fin n,
    part (flags (vecCoord r)) (a (pairCoord s c)) (b (pairCoord t d)) *
      gateC i r * gateC i s * gateC j c * gateC i t * gateC j d) = _
  simp only [gateC_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  by_cases h : flags (vecCoord i) = 0 <;> simp [part, h]

def TransportPasses (flags : Tensor (Flags m)) (a b : Tensor (CMat m n)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ o, 0 <
    ((transportResidual m n).eval (.cons flags (.cons a (.cons b (.cons (fun _ => ε) .nil))))).get .here o

theorem TransportPasses.at (flags : Tensor (Flags m)) (a b : Tensor (CMat m n))
    (h : TransportPasses flags a b) (i : Fin m) (j : Fin n) (hi : flags (vecCoord i) = 0) :
    a (pairCoord i j) = b (pairCoord i j) := by
  have hnorm : Complex.normSq (a (pairCoord i j) - b (pairCoord i j)) = 0 := by
    by_contra hne
    let ε := Complex.normSq (a (pairCoord i j) - b (pairCoord i j))
    let res (flag : ℤ) (z w : ℂ) :=
      ε - ((if flag - 0 = 0 then 1 else 0 : ℤ) : ℝ) * Complex.normSq (z - w)
    have hz := h ε (lt_of_le_of_ne (Complex.normSq_nonneg _) (fun he => hne he.symm)) (pairCoord i j)
    change 0 < ∑ u : Coord [m], ∑ v : Coord [m,n], ∑ w : Coord [m,n], ∑ _x : Coord [],
      res (flags u) (a v) (b w) * gateR i (u 0) * gateR i (v 0) * gateR j (v 1) *
        gateR i (w 0) * gateR j (w 1) at hz
    simp_rw [sumVector, sumMatrix] at hz
    change (0 : ℝ) < ∑ r : Fin m, ∑ s : Fin m, ∑ c : Fin n, ∑ t : Fin m, ∑ d : Fin n, ∑ _x : Coord [],
      res (flags (vecCoord r)) (a (pairCoord s c)) (b (pairCoord t d)) *
        gateR i r * gateR i s * gateR j c * gateR i t * gateR j d at hz
    simp [gateR_eq, mul_ite, res, hi, ε] at hz
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hnorm)

end
end AlpogeBuckmaster.Translation.TreeGauge
