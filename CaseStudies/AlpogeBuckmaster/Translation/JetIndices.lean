import Translation.JetSplineData

namespace AlpogeBuckmaster.Translation.JetSpline
open NumericalCertificates RealNode Breakdown.CertCell.GivenShape
noncomputable section

/-- A finite choice of nodal data or cell-interior data on one axis. -/
abbrev Axis.Dof (a : Axis) :=
  (Fin (a.cells+1) × Fin a.depth) ⊕ (Fin a.cells × Fin a.bubbles)

/-- Both rectangular blocks use row-major order, with the nodes stored first. -/
def Axis.address (a : Axis) : a.Dof ≃ Fin a.width :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

def Axis.paperDof (a : Axis) : a.Dof → JetDof
  | .inl (i,p) => .node i p
  | .inr (i,s) => .bubble i s

theorem address_node (a : Axis) (i : Fin (a.cells+1)) (p : Fin a.depth) :
    (a.address (.inl (i,p))).val = i.val*a.depth+p.val := by
  change p.val + a.depth*i.val = _
  ac_rfl

theorem address_bubble (a : Axis) (i : Fin a.cells) (s : Fin a.bubbles) :
    (a.address (.inr (i,s))).val = a.nodes+i.val*a.bubbles+s.val := by
  change a.nodes + (s.val + a.bubbles*i.val) = _
  ac_rfl

theorem index_paperDof (a : Axis) (d : a.Dof) :
    a.index (a.paperDof d) = some (a.address d).val := by
  rcases d with ⟨i,p⟩ | ⟨i,s⟩
  · simp [Axis.paperDof, Axis.index, Nat.le_of_lt_succ i.isLt, p.isLt, address_node]
  · simp [Axis.paperDof, Axis.index, i.isLt, s.isLt, address_bubble]

theorem exists_paperDof (a : Axis) (d : JetDof) (h : (a.index d).isSome = true) :
    ∃ q : a.Dof, a.paperDof q = d := by
  cases d with
  | node i p =>
    by_cases valid : i ≤ a.cells ∧ p < a.depth
    · exact ⟨.inl (⟨i,Nat.lt_succ_of_le valid.1⟩, ⟨p,valid.2⟩), rfl⟩
    · simp [Axis.index,valid] at h
  | bubble i s =>
    by_cases valid : i < a.cells ∧ s < a.bubbles
    · exact ⟨.inr (⟨i,valid.1⟩, ⟨s,valid.2⟩), rfl⟩
    · simp [Axis.index,valid] at h

/-- Summing over the paper's finite support visits each packed position exactly
once, including when the bubble block is empty. -/
theorem sum_paperDof {M : Type*} [AddCommMonoid M] (a : Axis) (w : Tensor (Vec n))
    (offset : ℕ) (f : JetDof → M) :
    (∑ d ∈ (a.decode w offset).dofs, f d) = ∑ d : a.Dof, f (a.paperDof d) := by
  classical
  symm
  apply Finset.sum_bij (fun d _ => a.paperDof d)
  · intro d _
    exact (index_isSome_iff a w offset _).mp (by rw [index_paperDof]; rfl)
  · intro d _ e _ he
    apply a.address.injective
    apply Fin.ext
    exact Option.some.inj ((index_paperDof a d).symm.trans ((congrArg a.index he).trans (index_paperDof a e)))
  · intro d hd
    have h := (index_isSome_iff a w offset _).mpr hd
    obtain ⟨q,hq⟩ := exists_paperDof a d h
    exact ⟨q, Finset.mem_univ _, hq⟩
  · intros
    rfl

end
end AlpogeBuckmaster.Translation.JetSpline
