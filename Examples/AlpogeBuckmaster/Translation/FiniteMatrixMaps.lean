import Certificate.PinCartesian
import Translation.PotentialCylEval

namespace AlpogeBuckmaster.Translation.PinCartesian

open NumericalCertificates RealNode
open private tuple_one from Translation.PotentialCylEval

noncomputable section

private def coordGate (i j : Fin p) : ℝ :=
  ((if (i.val : ℤ)-j.val=0 then 1 else 0 : ℤ) : ℝ)

private theorem coordGate_eq (i j : Fin p) : coordGate i j = if i=j then 1 else 0 := by
  simp [coordGate, sub_eq_zero, Fin.ext_iff.symm, apply_ite]

theorem matCoordEta (u : Coord [3,3]) : pairCoord (u 0) (u 1) = u := by
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun a => Fin.elim0 a) j) i

private theorem addMatrices_eval (A B : Tensor (Mat 3 3)) (i j : Fin 3) :
    (addMatrices.eval (.cons A (.cons B .nil))).get .here (pairCoord i j) =
      A (pairCoord i j)+B (pairCoord i j) := by
  change (∑ a : Coord [3,3], ∑ b : Coord [3,3], (A a+B b)*
    coordGate i (a 0)*coordGate j (a 1)*coordGate i (b 0)*coordGate j (b 1)) = _
  simp only [sumMatrix]
  change (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
    (A (pairCoord a b)+B (pairCoord c d))*coordGate i a*coordGate j b*coordGate i c*coordGate j d) = _
  simp [coordGate_eq,mul_ite]

theorem sumMatrices_eval (f : α → TensorMap Γ [Mat 3 3]) (is : List α) (env : Tuple Tensor Γ)
    (i j : Fin 3) : ((sumMatrices f is).eval env).get .here (pairCoord i j) =
      (is.map fun x => ((f x).eval env).get .here (pairCoord i j)).sum := by
  induction is with
  | nil => rfl
  | cons a is ih =>
    rw [sumMatrices, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, tuple_one ((f a).eval env),
      tuple_one ((sumMatrices f is).eval env)]
    change (addMatrices.eval (.cons _ (.cons _ .nil))).get .here (pairCoord i j) = _
    rw [addMatrices_eval, ih]
    rfl

end
end AlpogeBuckmaster.Translation.PinCartesian
