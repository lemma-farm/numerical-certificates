import Certificate.CreditPatch
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.CreditPatch
open NumericalCertificates RealNode
open ComplexNode (CMat CVec)
noncomputable section

private def gate (i j : Fin n) : ℝ := ((if (i.val : ℤ) - j.val = 0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_eq (i j : Fin n) : gate i j = if i = j then 1 else 0 := by
  simp [gate, sub_eq_zero, Fin.ext_iff.symm, apply_ite]

private theorem complexGate_eq (i j : Fin n) : (gate i j : ℂ) = if i = j then 1 else 0 := by
  rw [gate_eq]
  simp [apply_ite]

private def traceTerm (L : Tensor (Mat tests data)) (g : Fin data → ℂ) (o : Coord [tests]) : ℂ :=
  ∑ a : Coord [tests,data], ∑ u : Coord [data], (L a : ℂ) * g (u 0) * (gate (o 0) (a 0) : ℂ) *
    (gate (a 1) (u 0) : ℂ)

private theorem traceTerm_eval (L : Tensor (Mat tests data)) (g : Fin data → ℂ) (i : Fin tests) :
    traceTerm L g (vecCoord i) = ∑ d : Fin data, (L (pairCoord i d) : ℂ) * g d := by
  unfold traceTerm
  simp_rw [sumMatrix, sumVector]
  change (∑ j : Fin tests, ∑ a : Fin data, ∑ b : Fin data,
    (L (pairCoord j a) : ℂ) * g b * (gate i j : ℂ) * (gate a b : ℂ)) = _
  simp [complexGate_eq, mul_ite]

private def castTerm (B : Tensor (Mat tests tests)) (o : Coord [tests,tests]) : ℂ :=
  ∑ a : Coord [tests,tests], (B a : ℂ) * (gate (o 0) (a 0) : ℂ) * (gate (o 1) (a 1) : ℂ)

private theorem castTerm_eval (B : Tensor (Mat tests tests)) (i j : Fin tests) :
    castTerm B (pairCoord i j) = (B (pairCoord i j) : ℂ) := by
  unfold castTerm
  rw [sumMatrix]
  change (∑ a : Fin tests, ∑ b : Fin tests, (B (pairCoord a b) : ℂ) * (gate i a : ℂ) *
    (gate j b : ℂ)) = _
  simp [complexGate_eq, mul_ite]

private def quadraticTerm (A : Tensor (CMat n n)) (x : Tensor (CVec n)) : ℝ :=
  ∑ u : Coord [n], ∑ a : Coord [n,n], ∑ v : Coord [n],
    (star (x u) * A a * x v).re * gate (u 0) (a 0) * gate (a 1) (v 0)

private theorem quadraticTerm_eval (A : Tensor (CMat n n)) (x : Tensor (CVec n)) :
    quadraticTerm A x = ∑ i : Fin n, ∑ j : Fin n,
      (star (x (vecCoord i)) * A (pairCoord i j) * x (vecCoord j)).re := by
  unfold quadraticTerm
  simp_rw [sumMatrix, sumVector]
  change (∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ j : Fin n,
    (star (x (vecCoord i)) * A (pairCoord a b) * x (vecCoord j)).re * gate i a * gate b j) = _
  simp [gate_eq, mul_ite]

/-- Finite trace and both quadratic terms in the credit comparison. -/
theorem creditMargin_eval (B : Tensor (Mat tests tests)) (L : Tensor (Mat tests data))
    (credit : Tensor (CMat data data)) (g : Fin data → ℂ) (ε : ℝ) (o : Coord []) :
    ((creditMargin tests data).eval
      (.cons B (.cons L (.cons credit (.cons (fun u => g (u 0)) (.cons (fun _ => ε) .nil)))))).get .here o =
      let y (i : Fin tests) := ∑ d : Fin data, (L (pairCoord i d) : ℂ) * g d
      (∑ i : Fin tests, ∑ j : Fin tests, (star (y i) * (B (pairCoord i j) : ℂ) * y j).re) -
        (∑ i : Fin data, ∑ j : Fin data, (star (g i) * credit (pairCoord i j) * g j).re) + ε := by
  change quadraticTerm (castTerm B) (traceTerm L g) - quadraticTerm credit (fun u => g (u 0)) + ε + 0 + 0 + 0 = _
  simp only [add_zero, quadraticTerm_eval, traceTerm_eval, castTerm_eval]
  rfl

end
end AlpogeBuckmaster.Translation.CreditPatch
