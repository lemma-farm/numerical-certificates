import Certificate.AssemblyGammaNativeTail
import Translation.AssemblyGammaMatrices
import Translation.PlaneJoins

namespace AlpogeBuckmaster.Translation.AssemblyGamma

open NumericalCertificates
open PlaneJoins (coeffCoord gate gate_complex sum_coeffs)
open MvPolynomial (C X)
open Breakdown.CertCell Assembly CellCalculus

noncomputable section

def shiftedCoefficient (f : AssemblyElimination.Coeff d) (s a b : ℕ) : ℂ :=
  ∑ j, ∑ l, if a = j.val+s ∧ b = l.val then f j l else 0

private theorem contraction (f : Tensor (PolyColumns rows cols d)) (i : Fin rows) (j : Fin cols)
    (s a b : ℕ) :
    (∑ u : Coord [rows,cols,d+1,d+1], gate (k := .complex) i.val (u 0).val *
      gate (k := .complex) j.val (u 1).val * gate (k := .complex) a ((u 2).val+s) *
      gate (k := .complex) b (u 3).val * f u) =
    shiftedCoefficient (fun x y => f (coeffCoord i j x y)) s a b := by
  rw [sum_coeffs]
  change (∑ i', ∑ j', ∑ x : Fin (d+1), ∑ y : Fin (d+1),
    gate (k := .complex) i.val i'.val * gate (k := .complex) j.val j'.val *
      gate (k := .complex) a (x.val+s) * gate (k := .complex) b y.val *
      f (coeffCoord i' j' x y)) = _
  simp only [gate_complex, ← Fin.ext_iff (a := i), ← Fin.ext_iff (a := j), ite_mul,
    zero_mul, one_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, shiftedCoefficient, ite_and]

private theorem select_one (i : Fin rows) (j : Fin cols) (d : ℕ) :
    (∑ u : Coord [rows,cols,d+1,d+1], gate (k := .complex) i.val (u 0).val *
      gate (k := .complex) j.val (u 1).val * gate (k := .complex) 0 (u 2).val *
      gate (k := .complex) 0 (u 3).val) = 1 := by
  calc
    _ = shiftedCoefficient (d := d) (fun _ _ => 1) 0 0 0 := by
      simpa only [mul_one, Nat.add_zero] using
        contraction (fun _ => 1 : Tensor (PolyColumns rows cols d)) i j 0 0 0
    _ = 1 := by
      have atZero (x : Fin (d+1)) : 0 = x.val ↔ (0 : Fin (d+1)) = x :=
        (Fin.ext_iff (a := (0 : Fin (d+1))) (b := x)).symm
      simp only [shiftedCoefficient, Nat.add_zero, atZero, ite_and, Finset.sum_ite_irrel,
        Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The output coefficient at a location is the difference of the two padded
coefficients at the corresponding exponents. -/
theorem tailColumns_eval (F : Tensor (PolyColumns rows cols d))
    (G : Tensor (PolyColumns rows cols e)) (timesRadius : Bool) (i : Fin rows) (j : Fin cols)
    (a b : Fin (max (d+1) e + 1)) :
    (((tailColumns rows cols d e timesRadius).eval (.cons F (.cons G .nil))).get .here)
      (coeffCoord i j a b) =
      shiftedCoefficient (fun x y => F (coeffCoord i j x y)) (if timesRadius then 1 else 0) a.val b.val -
        shiftedCoefficient (fun x y => G (coeffCoord i j x y)) 0 a.val b.val := by
  let s : ℕ := if timesRadius then 1 else 0
  let W {degree : ℕ} (t a b : ℕ) (u : Coord [rows,cols,degree+1,degree+1]) : ℂ :=
    gate (k := .complex) i.val (u 0).val * gate (k := .complex) j.val (u 1).val *
      gate (k := .complex) a ((u 2).val+t) * gate (k := .complex) b (u 3).val
  have eval (h : Bool) :
      (((tailColumns rows cols d e h).eval (.cons F (.cons G .nil))).get .here)
        (coeffCoord i j a b) =
        ∑ u : Coord [rows,cols,d+1,d+1], ∑ v : Coord [rows,cols,e+1,e+1],
          ((W (if h then 1 else 0) a.val b.val u * F u) * W 0 0 0 v -
            W 0 0 0 u * (W 0 a.val b.val v * G v)) := by
    cases h <;> rfl
  rw [eval]
  change (∑ u : Coord [rows,cols,d+1,d+1], ∑ v : Coord [rows,cols,e+1,e+1],
    ((W s a.val b.val u * F u) * W 0 0 0 v -
    W 0 0 0 u * (W 0 a.val b.val v * G v))) = _
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hd : (∑ u : Coord [rows,cols,d+1,d+1], W 0 0 0 u) = 1 := select_one i j d
  have he : (∑ u : Coord [rows,cols,e+1,e+1], W 0 0 0 u) = 1 := select_one i j e
  rw [hd, he, one_mul, mul_one]
  exact congrArg₂ (· - ·) (contraction F i j s a.val b.val) (contraction G i j 0 a.val b.val)

private theorem physical_sub (f g : AssemblyElimination.Coeff d) :
    physical (fun i j => f i j - g i j) = physical f - physical g := by
  simp only [physical, map_sub, sub_mul, Finset.sum_sub_distrib]

private theorem shifted_physical (f : AssemblyElimination.Coeff d) (s m : ℕ) (fits : d+s ≤ m) :
    physical (d := m) (fun a b => shiftedCoefficient f s a.val b.val) = X 0 ^ s * physical f := by
  let term (a : Fin (m+1) × Fin (m+1)) (u : Fin (d+1) × Fin (d+1)) : Poly :=
    if a.1.val = u.1.val+s ∧ a.2.val = u.2.val then
      C (f u.1 u.2) * monomial a.1.val a.2.val else 0
  have lhs : physical (d := m) (fun a b => shiftedCoefficient f s a.val b.val) = ∑ a, ∑ u, term a u := by
    simp only [physical, shiftedCoefficient, Fintype.sum_prod_type, term, map_sum, Finset.sum_mul,
      apply_ite C, map_zero, ite_mul, zero_mul]
  rw [lhs, Finset.sum_comm, physical, Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  let a : Fin (m+1) := ⟨j.val+s, by have := j.isLt; omega⟩
  let b : Fin (m+1) := ⟨l.val, by have := l.isLt; omega⟩
  have ha (r : Fin (m+1)) : r.val = j.val+s ↔ r = a :=
    (Fin.ext_iff (a := r) (b := a)).symm
  have hb (r : Fin (m+1)) : r.val = l.val ↔ r = b :=
    (Fin.ext_iff (a := r) (b := b)).symm
  simp only [term, ha, hb, Fintype.sum_prod_type, ite_and, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [a, b, monomial, pow_add]
  ring

/-- The padded output represents the exact physical polynomial residual. -/
theorem tailColumns_physical (F : Tensor (PolyColumns rows cols d))
    (G : Tensor (PolyColumns rows cols e)) (timesRadius : Bool) (i : Fin rows) (j : Fin cols) :
    physical (fun a b => (((tailColumns rows cols d e timesRadius).eval
      (.cons F (.cons G .nil))).get .here) (coeffCoord i j a b)) =
    (if timesRadius then X 0 else 1) * physical (fun a b => F (coeffCoord i j a b)) -
      physical (fun a b => G (coeffCoord i j a b)) := by
  simp_rw [tailColumns_eval]
  rw [physical_sub,
    shifted_physical _ _ _ (by cases timesRadius <;> simp),
    shifted_physical _ _ _ (by simp)]
  cases timesRadius <;> simp

/-- On a resolved cell, the radial switch is determined by the inner wall. -/
theorem tailColumns_profiles {A : Type} {D : CellLayerData k A nE nM} {R : CellCalculusEntry D}
    (P : Profiles D d) (pr : Projections R) (K : Fin D.mesh.count) (ι : D.mesh.resolved K)
    (g : Weight k) (c : Grad) (F : Tensor (PolyColumns rows cols d))
    (G : Tensor (PolyColumns rows cols ((R.layouts K).layout ι.1).degCoef))
    (i : Fin rows) (j : Fin cols)
    (hf : physical (fun a b => F (coeffCoord i j a b)) = P.poly K ι.1 g c)
    (hg : physical (fun a b => G (coeffCoord i j a b)) = physical (pr K ι g c)) :
    physical (fun a b => (((tailColumns rows cols d _ (decide ((D.mesh.box K).r₁ ≠ 0))).eval
      (.cons F (.cons G .nil))).get .here) (coeffCoord i j a b)) =
      P.tail pr K ι g c := by
  rw [tailColumns_physical, hf, hg, Profiles.tail]
  by_cases h : (D.mesh.box K).r₁ = 0 <;> simp [radialHat, h]

end
end AlpogeBuckmaster.Translation.AssemblyGamma
