import Certificate.AssemblyGammaNativeInputs
import Translation.AssemblyGammaProfiles
import Translation.PlaneJoins
import Auxiliary.EnergyLeafLowSlots
import Auxiliary.ComplexCoordinates

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open NumericalCertificates RealNode
open PairSurrogate.Native (ProfileCoefficients)
open ComplexNode.CoordinateEvaluation (gate delta gate_cast)
open private profileCoord from Translation.AssemblyGammaProfiles
open private sum_cons from Auxiliary.EnergyLeafLowSlots
noncomputable section

private abbrev component : Grad ≃ Fin 9 := finProdFinEquiv

private def flatGate (j : Fin 9) (a b : Fin 3) : ℤ :=
  delta ((j.val : ℤ) - (3*(a.val : ℤ) + (b.val : ℤ)))

private theorem flatGate_eq (j : Fin 9) (a b : Fin 3) : flatGate j a b = gate j (component (a,b)) := by
  have eq : ((component (a,b)).val : ℤ) = 3*(a.val : ℤ) + (b.val : ℤ) := by
    change ((b.val + 3*a.val : ℕ) : ℤ) = _
    push_cast
    ring
  rw [ComplexNode.CoordinateEvaluation.gate, eq]
  rfl

/-- The exact gather preserves the profile table's label and weight order. -/
theorem profileColumns_eval (x : Tensor (ProfileCoefficients m k d)) (mode : Fin m) :
    (profileColumns m k d mode).eval (.cons x .nil) =
      .cons (fun o : Coord [9,k+k,d+1,d+1] =>
        let c := component.symm (o 0)
        x (profileCoord mode (o 1) c.1 c.2 (o 2) (o 3))) .nil := by
  apply congrArg (fun p : Tensor (PolyColumns 9 (k+k) d) => Tuple.cons p .nil)
  funext o
  let j : Fin 9 := o 0
  let h : Fin (k+k) := o 1
  let r : Fin (d+1) := o 2
  let z : Fin (d+1) := o 3
  change (∑ u : Coord [m,k+k,3,3,d+1,d+1],
    (gate (u 0) mode : ℂ) * (gate (u 1) h : ℂ) * (flatGate j (u 2) (u 3) : ℂ) *
      (gate r (u 4) : ℂ) * (gate z (u 5) : ℂ) * x u) =
      x (profileCoord mode h (component.symm j).1 (component.symm j).2 r z)
  rw [sum_cons]
  simp_rw [sum_cons (a := k+k),sum_cons (a := 3),sumMatrix]
  change (∑ l : Fin m, ∑ g : Fin (k+k), ∑ a : Fin 3, ∑ b : Fin 3,
    ∑ i : Fin (d+1), ∑ p : Fin (d+1),
      (gate l mode : ℂ) * (gate g h : ℂ) * (flatGate j a b : ℂ) *
      (gate r i : ℂ) * (gate z p : ℂ) * x (profileCoord l g a b i p)) = _
  simp only [flatGate_eq,gate_cast,mul_ite,ite_mul,zero_mul,mul_zero,one_mul,mul_one,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have move (l : Fin m) (g : Fin (k+k)) (a b : Fin 3) :
      (if j = component (a,b) then if g = h then if l = mode then
        x (profileCoord l g a b r z) else 0 else 0 else 0) =
      (if l = mode then if g = h then if j = component (a,b) then
        x (profileCoord l g a b r z) else 0 else 0 else 0) := by
    split_ifs <;> rfl
  simp only [move,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  let f (c : Grad) := if j = component c then x (profileCoord mode h c.1 c.2 r z) else 0
  change (∑ a : Fin 3, ∑ b : Fin 3, f (a,b)) = _
  rw [← Fintype.sum_prod_type f, ← component.symm.sum_comp f]
  simp [f]

end
end AlpogeBuckmaster.Translation.AssemblyGamma
