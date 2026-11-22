import Translation.StepProfile

namespace AlpogeBuckmaster.Translation.StepPhase
open NumericalCertificates RealNode Breakdown.CellReduction.Instantiation
noncomputable section

private def gate (a b : ℤ) : ℝ := ((if a-b=0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_fin (a b : Fin k) : gate a.val b.val = if a=b then 1 else 0 := by
  by_cases e : a=b <;> simp [gate,sub_eq_zero,e,Fin.ext_iff.symm]

private theorem entry (i : Fin m) (p : Fin k) (f : Coord [m,k] → ℝ) :
    (∑ u : Coord [m,k], ∑ _ : Coord [],
      gate (u 0).val i.val * f u * gate p.val (u 1).val) = f (pairCoord i p) := by
  rw [sumMatrix]
  change (∑ a : Fin m, ∑ b : Fin k, ∑ _ : Coord [],
    gate a.val i.val * f (pairCoord a b) * gate p.val b.val) = _
  simp [gate_fin,ite_mul,mul_ite,Coord]

/-- The first row encodes the zero polynomial and the last row encodes the
constant one, coefficient by coefficient, for every degree budget. -/
theorem end_coefficients (w : (certificate n d).witness) (p : Fin (d+1)) :
    coefficients n d w.val (pairCoord 0 p) = 0 ∧
      coefficients n d w.val (pairCoord (Fin.last (n+1)) p) = if p=0 then 1 else 0 := by
  let c := coefficients n d w.val
  have checks (ε : ℝ) (hε : 0 < ε) := w.property (.cons (fun _ => ε) .nil) ⟨fun _ => hε,trivial⟩
  have zero (a : ℝ) (h : ∀ ε : ℝ, 0 < ε → 0 < ε - |a|) : a=0 := by
    by_contra hn
    simpa using h _ (abs_pos.mpr hn)
  constructor
  · apply zero
    intro ε hε
    have h := (checks ε hε).2.2.2.2.1 (vecCoord p)
    change 0 < ∑ u : Coord [n+2,d+1], ∑ _ : Coord [],
      gate (u 0).val 0 * (ε-Real.sqrt ((c u)^2)) * gate p.val (u 1).val at h
    simp only [Real.sqrt_sq_eq_abs] at h
    exact h.trans_eq (entry 0 p (fun u => ε-|c u|))
  · apply sub_eq_zero.mp
    apply zero
    intro ε hε
    have h := (checks ε hε).2.2.2.2.2.1 (vecCoord p)
    change 0 < ∑ u : Coord [n+2,d+1], ∑ _ : Coord [],
      gate (u 0).val (n+1 : ℕ) * (ε-Real.sqrt ((c u-gate p.val 0)^2)) * gate p.val (u 1).val at h
    simp only [Real.sqrt_sq_eq_abs] at h
    have e := entry (Fin.last (n+1)) p (fun u => ε-|c u-gate p.val 0|)
    have hp : gate p.val 0 = if p=0 then 1 else 0 := gate_fin p 0
    rw [hp] at e h
    exact h.trans_eq e

/-- Exact end polynomials for the same finite profile as the integral. -/
theorem end_pieces (w : (certificate n d).witness) :
    (decode n d w.val).piece 0 = 0 ∧ (decode n d w.val).piece (n+1) = 1 := by
  constructor
  · change (decode n d w.val).piece (0 : Fin (n+2)).val = 0
    simp [decode,(end_coefficients w _).1]
  · change (decode n d w.val).piece (Fin.last (n+1)).val = 1
    simp only [decode,Fin.is_lt,↓reduceDIte]
    change (∑ p : Fin (d+1), Polynomial.monomial p.val (coefficients n d w.val (pairCoord (Fin.last (n+1)) p))) = 1
    simp_rw [(end_coefficients w _).2]
    simp [apply_ite (Polynomial.monomial _), Polynomial.monomial_zero_left]

end
end AlpogeBuckmaster.Translation.StepPhase
