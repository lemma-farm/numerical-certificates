import Certificate.AssemblyRowFunctionalNativeBand
import Translation.AssemblyRowCrossCoefficients
import Translation.TreeCandidateProgramTools
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.AssemblyRows.NativeBand

open NumericalCertificates
open TreeCandidate.Program (read read_pairKernel read_pipeMaps)
open AssemblyElimination (Coeff ofCoeff)
open private collect product conjugate from Translation.AssemblyRowCrossCoefficients

noncomputable section

def tableCoeff (p : Tensor (CoefficientTable d)) : Coeff d :=
  fun i j => p (pairCoord i j)

private def gate (a b : ℤ) : ℂ :=
  ((if a - b = 0 then 1 else 0 : ℤ) : ℂ)

private theorem gate_eq (a b : ℤ) : gate a b = if a = b then 1 else 0 := by
  by_cases h : a = b <;> simp [gate, sub_eq_zero, h]

private theorem gate_nat (a b : ℕ) : gate a b = if a = b then 1 else 0 := by
  simp only [gate_eq, Int.natCast_inj]

private theorem gate_add (a b c : ℕ) : gate a ((b : ℤ) + c) = if a = b + c then 1 else 0 := by
  rw [← Nat.cast_add, gate_nat]

private theorem gate_fin {n : ℕ} (a b : Fin n) :
    gate a.val b.val = if a = b then 1 else 0 := by
  simp [gate_eq, Fin.ext_iff]

theorem convolution_eval (a : Tensor (CoefficientTable d)) (b : Tensor (CoefficientTable e))
    (i j : Fin (d + e + 1)) :
    ((conjugateConvolution d e).eval (.cons a (.cons b .nil))).get .here (pairCoord i j) =
      product (conjugate (tableCoeff a)) (tableCoeff b) i j := by
  change (∑ u : Coord [d+1,d+1], ∑ v : Coord [e+1,e+1],
    starRingEnd ℂ (a u) * b v *
      gate i.val ((u 0).val + (v 0).val) * gate j.val ((u 1).val + (v 1).val)) = _
  unfold product collect
  simp only [sumMatrix, Fintype.sum_prod_type, Prod.ext_iff, Fin.ext_iff]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  change starRingEnd ℂ (a (pairCoord p q)) * b (pairCoord r s) *
      gate i.val ((p.val : ℤ) + r.val) * gate j.val ((q.val : ℤ) + s.val) =
    (if i.val = p.val + r.val ∧ j.val = q.val + s.val
      then starRingEnd ℂ (a (pairCoord p q)) * b (pairCoord r s) else 0)
  by_cases hi : i.val = p.val + r.val <;> by_cases hj : j.val = q.val + s.val <;>
    simp [gate_add, hi, hj] <;> simp [gate_eq]

theorem extend_eval (h : d ≤ out) (a : Tensor (CoefficientTable d)) (i j : Fin (out + 1)) :
    ((extendCoefficients d out).eval (.cons a .nil)).get .here (pairCoord i j) =
      crossPad (ofCoeff (tableCoeff a)) h i j := by
  change (∑ u : Coord [d+1,d+1], a u * gate i.val (u 0).val * gate j.val (u 1).val) = _
  unfold crossPad collect
  simp only [sumMatrix, Fintype.sum_prod_type, Prod.ext_iff, Fin.ext_iff, Fin.val_castLE]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  change a (pairCoord p q) * gate i.val p.val * gate j.val q.val =
    (if i.val = p.val ∧ j.val = q.val then a (pairCoord p q) else 0)
  by_cases hi : i.val = p.val <;> by_cases hj : j.val = q.val <;>
    simp [gate_nat, hi, hj]

theorem subtract_eval (a b : Tensor (CoefficientTable d)) (i j : Fin (d + 1)) :
    ((subtractCoefficients d).eval (.cons a (.cons b .nil))).get .here (pairCoord i j) =
      a (pairCoord i j) - b (pairCoord i j) := by
  change (∑ u : Coord [d+1,d+1], ∑ v : Coord [d+1,d+1],
    (a u - b v) * gate i.val (u 0).val * gate j.val (u 1).val *
      gate i.val (v 0).val * gate j.val (v 1).val) = _
  simp_rw [sumMatrix]
  change (∑ p : Fin (d+1), ∑ q : Fin (d+1), ∑ r : Fin (d+1), ∑ s : Fin (d+1),
    (a (pairCoord p q) - b (pairCoord r s)) * gate i.val p.val * gate j.val q.val *
      gate i.val r.val * gate j.val s.val) = _
  simp [gate_fin, mul_ite]

theorem signedTerm_read (a b c e : Coefficients P d) (w : Tensor P) (i j : Fin (d+d+1)) :
    read (signedTerm a b c e) w (pairCoord i j) =
      product (conjugate (tableCoeff (read a w))) (tableCoeff (read b w)) i j -
      product (conjugate (tableCoeff (read c w))) (tableCoeff (read e w)) i j := by
  unfold signedTerm
  rw [read_pairKernel, subtract_eval, read_pairKernel, convolution_eval, read_pairKernel, convolution_eval]

end
end AlpogeBuckmaster.Translation.AssemblyRows.NativeBand
