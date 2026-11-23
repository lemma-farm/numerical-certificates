import Auxiliary.JetReflection
import Translation.JetCoefficients
import Translation.JetIndices
import Translation.JetMesh

namespace AlpogeBuckmaster.Translation.JetSpline
open NumericalCertificates RealNode Breakdown.CertCell.GivenShape
noncomputable section

/-- Reverse the node number among nodes, or the cell number among cells.
Derivative and bubble orders are unchanged. -/
private def reverseDof (a : Axis) : a.Dof → a.Dof
  | .inl (i,p) => .inl (i.rev,p)
  | .inr (i,p) => .inr (i.rev,p)

private theorem reverse_paperDof (x : Axis) (w : Tensor (Vec n)) (o : ℕ) (q : x.Dof) :
    (x.decode w o).reflectDof (x.paperDof q) = x.paperDof (reverseDof x q) := by
  rcases q with ⟨i,p⟩ | ⟨i,s⟩ <;>
    simp [reverseDof, Axis.paperDof, JetAxis.reflectDof, Axis.decode,
      Breakdown.CellCert.GivenFields.cellCount, Fin.val_rev] <;> omega

/-- The two positive-slack tables in the DSL imply the coefficient reflection
identity for every source index on which the paper requires it. -/
theorem reflected_coefficients (t x : Axis) (odd conj : Bool) (w : Tensor (Data t x))
    (pass : ∀ ε : ℝ, 0 < ε →
      let out := (reflection t x odd conj).eval (.cons w (.cons (fun _ => ε) .nil))
      (∀ u, 0 < out.get (.next .here) u) ∧ (∀ u, 0 < out.get (.next (.next .here)) u)) :
    let H := decode t x w
    ∀ d, ∀ e ∈ H.xAxis.dofs, H.coef d (H.xAxis.reflectDof e) =
      (if odd then -1 else 1)*JetAxis.dofSign e*
        (if conj then starRingEnd ℂ (H.coef d e) else H.coef d e) := by
  intro H d e he
  cases hd : t.index d with
  | none =>
    rw [show H.coef d (H.xAxis.reflectDof e) = 0 from decode_unsupported w _ _ (.inl hd),
      show H.coef d e = 0 from decode_unsupported w _ _ (.inl hd), map_zero, ite_self, mul_zero]
  | some k =>
    obtain ⟨r,rfl⟩ := exists_paperDof t d (by rw [hd]; rfl)
    obtain ⟨q,rfl⟩ := exists_paperDof x e ((index_isSome_iff x w (t.cells+1) e).mpr he)
    let c := (coefficients t x (.here : Slot [Data t x] _)).eval (.cons w .nil)
    have entry (s : x.Dof) : H.coef (t.paperDof r) (x.paperDof s) =
        c (pairCoord (t.address r) (x.address s)) :=
      decode_coef_eq_table w _ _ _ _ (index_paperDof t r) (index_paperDof x s)
    rw [show H.xAxis.reflectDof (x.paperDof q) = x.paperDof (reverseDof x q) from
      reverse_paperDof x w (t.cells+1) q, entry, entry]
    apply sub_eq_zero.mp
    by_contra hn
    let δ := ‖c (pairCoord (t.address r) (x.address (reverseDof x q))) -
      (if odd then -1 else 1)*JetAxis.dofSign (x.paperDof q)*
        (if conj then starRingEnd ℂ (c (pairCoord (t.address r) (x.address q)))
         else c (pairCoord (t.address r) (x.address q)))‖
    have positive := pass δ (norm_pos_iff.mpr hn)
    rcases q with ⟨i,p⟩ | ⟨i,s⟩
    · have h := positive.1 (reflectionCoord (t.address r) i p)
      rw [node_reflection_margin t x odd conj w δ (t.address r) i p
        (x.address (.inl (i,p))) (x.address (.inl (i.rev,p))) (address_node ..) (address_node ..)] at h
      exact lt_irrefl _ (show (0 : ℝ) < 0 by simpa only [δ,c,reverseDof,Axis.paperDof,JetAxis.dofSign,sub_self] using h)
    · have h := positive.2 (reflectionCoord (t.address r) i s)
      rw [bubble_reflection_margin t x odd conj w δ (t.address r) i s
        (x.address (.inr (i,s))) (x.address (.inr (i.rev,s))) (address_bubble ..) (address_bubble ..)] at h
      exact lt_irrefl _ (show (0 : ℝ) < 0 by simpa only [δ,c,reverseDof,Axis.paperDof,JetAxis.dofSign,sub_self] using h)

/-- Interpret the complete reflection region on a single shared spline. -/
theorem reflection_conditions (t x : Axis) (odd conj : Bool) (w : Tensor (Data t x))
    (pass : ∀ ε : ℝ, 0 < ε →
      (⟨[[x.cells+1],[t.width,x.cells+1,x.depth],[t.width,x.cells,x.bubbles]],
        reflection t x odd conj⟩ : Region (Data t x) [R0]).Mem w (.cons (fun _ => ε) .nil)) :
    let H := decode t x w
    IsSymmetricAxis H.xAxis ∧ (if conj then H.IsConjReflectFixed odd else H.IsReflectFixed odd) := by
  intro H
  refine ⟨symmetric_axis t x w odd conj (fun ε he => (pass ε he).1), ?_⟩
  have coef := reflected_coefficients t x odd conj w
    (fun ε he => ⟨(pass ε he).2.1, (pass ε he).2.2.1⟩)
  cases conj <;> exact coef

end
end AlpogeBuckmaster.Translation.JetSpline
