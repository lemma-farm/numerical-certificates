import Certificate.AssemblyGammaNativePin
import Translation.AssemblyGammaProfiles
import Translation.InstanceDataPins
import Auxiliary.TreeGaugeKernel
import Translation.PlaneJoins

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open NumericalCertificates RealNode PlaneJoins MvPolynomial
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open InstanceDataPins (Coefficients)
open PotentialEntry (read)
open private profileCoord from Translation.AssemblyGammaProfiles
open private coefficient pad_eval from Translation.InstanceDataPins
open private ref from Translation.AssemblyGammaPolynomials
noncomputable section

private theorem gate_fin (p q : Fin n) :
    gate (k := .complex) p.val q.val = if p = q then 1 else 0 := by
  simp only [gate_complex, Fin.ext_iff]

theorem pinProfileCoefficients_eval
    (f : Tensor ⟨.complex,[m,k+k,3,3,d+1,d+1]⟩)
    (label : Fin m) (pin : Fin k) (a b : Fin 3) :
    (pinProfileCoefficients m k d label pin a b).eval (.cons f .nil) =
      .cons (fun o => f (profileCoord label (finSumFinEquiv (.inr pin)) a b (o 0) (o 1))) .nil := by
  let col : Fin (k+k) := finSumFinEquiv (.inr pin)
  have val_col : col.val = k+pin.val := rfl
  let out (o : Coord [d+1,d+1]) : ℂ :=
    ∑ p : Coord [m,k+k,3,3,d+1,d+1], f p *
      ((gate (k := .real) (p 0).val label.val * gate (k := .real) (p 1).val col.val *
        gate (k := .real) (p 2).val a.val * gate (k := .real) (p 3).val b.val : ℝ) : ℂ) *
      gate (k := .complex) (o 0).val (p 4).val * gate (k := .complex) (o 1).val (p 5).val
  change (Tuple.cons out .nil : Tuple Tensor [Coefficients d]) = _
  apply congrArg (fun F : Tensor (Coefficients d) => Tuple.cons F .nil)
  funext o
  let i : Fin (d+1) := o 0
  let j : Fin (d+1) := o 1
  unfold out
  rw [sum_coord_cons]
  simp_rw [sum_coord_cons (s := [3,3,d+1,d+1]), sum_coeffs]
  change (∑ l : Fin m, ∑ g : Fin (k+k), ∑ x : Fin 3, ∑ y : Fin 3,
    ∑ p : Fin (d+1), ∑ q : Fin (d+1), f (profileCoord l g x y p q) *
      ((gate (k := .real) l.val label.val * gate (k := .real) g.val col.val *
        gate (k := .real) x.val a.val * gate (k := .real) y.val b.val : ℝ) : ℂ) *
      gate (k := .complex) i.val p.val * gate (k := .complex) j.val q.val) =
    f (profileCoord label col a b i j)
  have castGate (u v : ℕ) : (gate (k := .real) u v : ℂ) = gate (k := .complex) u v := rfl
  simp only [Complex.ofReal_mul, castGate, gate_fin, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

theorem pinDifference_eval (f g : Tensor (Coefficients d)) :
    (pinDifference d).eval (.cons f (.cons g .nil)) = .cons (fun o => f o - g o) .nil := by
  let out (o : Coord [d+1,d+1]) : ℂ :=
    ∑ p : Coord [d+1,d+1], ∑ q : Coord [d+1,d+1], (f p - g q) *
      gate (k := .complex) (o 0).val (p 0).val * gate (k := .complex) (o 1).val (p 1).val *
      gate (k := .complex) (o 0).val (q 0).val * gate (k := .complex) (o 1).val (q 1).val
  change (Tuple.cons out .nil : Tuple Tensor [Coefficients d]) = _
  apply congrArg (fun F : Tensor (Coefficients d) => Tuple.cons F .nil)
  funext o
  let i : Fin (d+1) := o 0
  let j : Fin (d+1) := o 1
  have coord : pairCoord i j = o := by
    funext x
    fin_cases x <;> rfl
  simp_rw [out, sumMatrix]
  change (∑ a : Fin (d+1), ∑ b : Fin (d+1), ∑ p : Fin (d+1), ∑ q : Fin (d+1),
    (f (pairCoord a b) - g (pairCoord p q)) * gate (k := .complex) i.val a.val *
      gate (k := .complex) j.val b.val * gate (k := .complex) i.val p.val *
      gate (k := .complex) j.val q.val) = f o - g o
  simp only [gate_fin, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, coord]

private theorem sum_pad {M : Type*} [AddCommMonoid M] (h : d ≤ e) (f : Fin (d+1) → M) :
    (∑ i : Fin (e+1), if hi : i.val < d+1 then f ⟨i.val,hi⟩ else 0) = ∑ i, f i := by
  let F (i : ℕ) := if hi : i < d+1 then f ⟨i,hi⟩ else 0
  change (∑ i : Fin (e+1), F i.val) = _
  rw [Fin.sum_univ_eq_sum_range F, ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))]
  · rw [← Fin.sum_univ_eq_sum_range F]
    simp only [F,Fin.isLt,dite_true]
  · intro i _ hi
    simp only [Finset.mem_range] at hi
    exact dite_eq_right hi

private def tablePoly (f : Tensor (Coefficients d)) (A B : ℕ → Poly) : Poly :=
  ∑ i : Fin (d+1), ∑ j : Fin (d+1), C (f (pairCoord i j)) * A i.val * B j.val

private theorem tablePoly_pad (f : Tensor (Coefficients d)) (h : d ≤ e) (A B : ℕ → Poly) :
    tablePoly (read (InstanceDataPins.pad d e) f) A B = tablePoly f A B := by
  unfold tablePoly
  simp only [pad_eval, coefficient, CellPolynomials.decodeCellPoly]
  have inner (i : Fin (e+1)) :
      (∑ j : Fin (e+1), C (if hi : i.val < d+1 then
        if hj : j.val < d+1 then f (pairCoord ⟨i.val,hi⟩ ⟨j.val,hj⟩) else 0 else 0) *
          A i.val * B j.val) =
      if hi : i.val < d+1 then
        ∑ j : Fin (d+1), C (f (pairCoord ⟨i.val,hi⟩ j)) * A i.val * B j.val else 0 := by
    split_ifs with hi
    · simpa only [apply_dite C, dite_mul, C_0, zero_mul] using
        (sum_pad h (fun j : Fin (d+1) => C (f (pairCoord ⟨i.val,hi⟩ j)) * A i.val * B j.val))
    · simp
  exact (Finset.sum_congr rfl (fun i _ => inner i)).trans
    (sum_pad h (fun i : Fin (d+1) => ∑ j : Fin (d+1), C (f (pairCoord i j)) * A i.val * B j.val))

theorem physical_pad (f : Tensor (Coefficients d)) (h : d ≤ e) :
    physical (fun i j => read (InstanceDataPins.pad d e) f (pairCoord i j)) =
      physical (fun i j => f (pairCoord i j)) := by
  simpa only [physical, monomial, tablePoly, mul_assoc] using
    (tablePoly_pad f h (fun i => X 0 ^ i) (fun j => X 1 ^ j))

theorem reference_pad (box : CellBox) (f : Tensor (Coefficients d)) (h : d ≤ e) :
    reference box (fun i j => read (InstanceDataPins.pad d e) f (pairCoord i j)) =
      reference box (fun i j => f (pairCoord i j)) :=
  tablePoly_pad f h (fun i => ref 0 box.r₁ box.r₂ ^ i) (fun j => ref 1 box.z₁ box.z₂ ^ j)

end
end AlpogeBuckmaster.Translation.AssemblyGamma
