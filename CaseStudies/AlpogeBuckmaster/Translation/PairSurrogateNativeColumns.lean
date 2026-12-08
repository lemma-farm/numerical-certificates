import Translation.PairSurrogatePolynomial
import Certificate.PairSurrogateNativeColumns

namespace AlpogeBuckmaster.Translation.PairSurrogate.Native

open NumericalCertificates RealNode ComplexNode AssemblyGamma
open ComplexNode.CoordinateEvaluation
open private profileCoord from Translation.AssemblyGammaProfiles
open private sum_cons from Auxiliary.EnergyLeafLowSlots
noncomputable section

private def selected (x : Tensor (ProfileCoefficients m k d)) (mode : Fin m) (act : Fin (k+k)) :
    Tensor (PolynomialCoefficients 9 d) :=
  fun o =>
    let c := (finProdFinEquiv : Grad ≃ Fin 9).symm (o 0)
    x (profileCoord mode act c.1 c.2 (o 1) (o 2))

private def flatGate (j : Fin 9) (a b : Fin 3) : ℤ :=
  delta ((j.val : ℤ) - (3*(a.val : ℤ) + (b.val : ℤ)))

private theorem flatGate_eq (j : Fin 9) (a b : Fin 3) :
    flatGate j a b = ComplexNode.CoordinateEvaluation.gate j ((finProdFinEquiv : Grad ≃ Fin 9) (a,b)) := by
  have eq : (((finProdFinEquiv : Grad ≃ Fin 9) (a,b)).val : ℤ) = 3*(a.val : ℤ) + (b.val : ℤ) := by
    change ((b.val + 3*a.val : ℕ) : ℤ) = _
    push_cast
    ring
  rw [ComplexNode.CoordinateEvaluation.gate, eq]
  rfl

theorem targetSlice_eval (x : Tensor (ProfileCoefficients m k d)) (mode : Fin m) (act : Fin (k+k)) :
    (targetSlice m k d mode act).eval (.cons x .nil) = .cons (selected x mode act) .nil := by
  apply congrArg (fun a : Tensor (PolynomialCoefficients 9 d) => Tuple.cons a .nil)
  funext o
  let j : Fin 9 := o 0
  let a : Fin (d+1) := o 1
  let b : Fin (d+1) := o 2
  let flatten : Grad ≃ Fin 9 := finProdFinEquiv
  change (∑ u : Coord [m,k+k,3,3,d+1,d+1],
    (ComplexNode.CoordinateEvaluation.gate (u 0) mode : ℂ) * (ComplexNode.CoordinateEvaluation.gate (u 1) act : ℂ) *
    (flatGate j (u 2) (u 3) : ℂ) * (ComplexNode.CoordinateEvaluation.gate a (u 4) : ℂ) * (ComplexNode.CoordinateEvaluation.gate b (u 5) : ℂ) * x u) = _
  rw [sum_cons]
  simp_rw [sum_cons (a := k+k), sum_cons (a := 3), sumMatrix]
  change (∑ l : Fin m, ∑ g : Fin (k+k), ∑ c : Fin 3, ∑ e : Fin 3, ∑ r : Fin (d+1), ∑ z : Fin (d+1),
    (ComplexNode.CoordinateEvaluation.gate l mode : ℂ) * (ComplexNode.CoordinateEvaluation.gate g act : ℂ) * (flatGate j c e : ℂ) *
      (ComplexNode.CoordinateEvaluation.gate a r : ℂ) * (ComplexNode.CoordinateEvaluation.gate b z : ℂ) * x (profileCoord l g c e r z)) = selected x mode act o
  simp only [flatGate_eq, gate_cast, mul_ite, ite_mul, zero_mul, mul_zero, one_mul, mul_one,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have move (l : Fin m) (g : Fin (k+k)) (c e : Fin 3) :
      (if j = (finProdFinEquiv : Grad ≃ Fin 9) (c,e) then if g = act then if l = mode then
        x (profileCoord l g c e a b) else 0 else 0 else 0) =
      (if l = mode then if g = act then if j = flatten (c,e) then
        x (profileCoord l g c e a b) else 0 else 0 else 0) := by
    split_ifs <;> rfl
  simp only [move, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  let f (c : Grad) := if j = flatten c then x (profileCoord mode act c.1 c.2 a b) else 0
  change (∑ c : Fin 3, ∑ e : Fin 3, f (c,e)) = _
  rw [← Fintype.sum_prod_type f, ← flatten.symm.sum_comp f]
  simp [f, selected, flatten]
  rfl

theorem target_from_profiles {D : Breakdown.CertCell.CellLayerData k C nE nM}
    (A : Profiles D d) (K : Fin D.mesh.count) (i : Fin k) (ι : A.labels) :
    (targetSlice _ _ _ (Fintype.equivFin A.labels ι) (finSumFinEquiv (.inl i : Weight k))).eval
      (.cons (A.coefficients K) .nil) = .cons (actuatorCoefficients A K i ι.1) .nil := by
  rw [targetSlice_eval]
  congr 1
  funext o
  simp [selected, actuatorCoefficients, ι.property]

theorem zeroEnvelope_at (x : Tensor P) (e : ℕ) (p : ℝ × ℝ) :
    polyTensorAt (((zeroEnvelope (P := P) e).eval (.cons x .nil)).get .here) p 0 = 0 := by
  have hd (u : Coord [1,e+1,e+1]) : ((zeroEnvelope (P := P) e).eval (.cons x .nil)).get .here u = 0 := rfl
  simp [polyTensorAt, physical, hd]

end
end AlpogeBuckmaster.Translation.PairSurrogate.Native
