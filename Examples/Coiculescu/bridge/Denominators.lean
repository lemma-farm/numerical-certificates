import bridge.Layout

namespace NonUniqueEuler.Verify.Contract

open NumericalCertificates TensorMap

/-- All rational fields, including the path vertices, have positive denominators.
The output axis addresses every second coordinate of the master tensor. -/
def denominatorCertificate (l : Layout) : Certificate (Master l) [] where
  premise := ⟨[], .ret .nil⟩
  conclusion := ⟨[[l.slots]], tensorMap [raw] =>
    letTensor d : (⟨.real,[l.slots]⟩ : TensorTy) :=
      ∑ᵀ (i) over [raw[j]] => raw.toReal * (indexEq j (2 * i + 1) : Expr _ .int).toReal;
    yieldTensors [d]⟩

private theorem denominator_eval {l : Layout} (w : Tensor (Master l)) (o : Coord [l.slots]) :
    ((denominatorCertificate l).conclusion.residuals.eval (.cons w .nil)).get .here o =
      (readInt w (l.fieldIndex.symm (o 0)) 1 : Real) := by
  let i : Fin l.slots := o 0
  let k := masterIndex (l.fieldIndex.symm i) 1
  have hk : (k.val : Int) = 2 * (o 0).val + 1 := by
    change (↑(finProdFinEquiv (l.fieldIndex (l.fieldIndex.symm i), (1 : Fin 2))).val : Int) =
      2 * i.val + 1
    have hi : l.fieldIndex (l.fieldIndex.symm i) = i := Equiv.apply_symm_apply _ _
    rw [hi]
    simp [finProdFinEquiv, add_comm]
  let e : Fin (l.slots * 2) ≃ Coord [l.slots * 2] :=
    ⟨vectorCoord, (· 0), fun _ => rfl, fun i => funext (Fin.cases rfl (fun j => j.elim0))⟩
  change (∑ j : Coord [l.slots * 2], (w j : Real) *
    ((if ((j 0).val : Int) - (2 * (o 0).val + 1) = 0 then 1 else 0 : Int) : Real)) =
      (w (vectorCoord k) : Real)
  rw [← e.sum_comp]
  change (∑ j : Fin (l.slots * 2), (w (vectorCoord j) : Real) *
    ((if (j.val : Int) - (2 * (o 0).val + 1) = 0 then 1 else 0 : Int) : Real)) = _
  rw [← hk]
  simp [sub_eq_zero, Fin.val_inj, apply_ite]

theorem denominatorCertificate_mem_iff {l : Layout} (w : Tensor (Master l)) :
    (denominatorCertificate l).conclusion.Mem w .nil ↔
      ∀ f : Field l, 0 < readInt w f 1 := by
  change (∀ o : Coord [l.slots],
    0 < ((denominatorCertificate l).conclusion.residuals.eval (.cons w .nil)).get .here o) ∧ True ↔ _
  simp only [denominator_eval, Int.cast_pos, and_true]
  constructor
  · intro h f
    simpa [vectorCoord] using h (vectorCoord (l.fieldIndex f))
  · intro h i
    exact h (l.fieldIndex.symm (i 0))

end NonUniqueEuler.Verify.Contract
