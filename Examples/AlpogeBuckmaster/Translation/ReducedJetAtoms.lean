import Translation.ReducedJet

namespace AlpogeBuckmaster.Translation.ReducedJet
open NumericalCertificates RealNode
open ProfileKey (C0 C3)
noncomputable section

theorem Formula.value_congr (f : Formula) {v w : AtomValues}
    (h : ∀ s a b, (s,a,b) ∈ f.atoms → v s a b = w s a b) : f.value v = f.value w := by
  induction f with
  | integer _ | imaginary _ => rfl
  | source s a b => exact h s a b (by simp [Formula.atoms])
  | neg u hu => exact congrArg Neg.neg (hu h)
  | add u r hu hr =>
    exact congrArg₂ (fun x y : ℂ => x+y)
      (hu (fun s a b e => h s a b (List.mem_append_left _ e)))
      (hr (fun s a b e => h s a b (List.mem_append_right _ e)))
  | mul u r hu hr =>
    exact congrArg₂ (fun x y : ℂ => x*y)
      (hu (fun s a b e => h s a b (List.mem_append_left _ e)))
      (hr (fun s a b e => h s a b (List.mem_append_right _ e)))
  | pow u n hu => exact congrArg (fun t : ℂ => t^n) (hu h)

def Axis.advanceAtom (a : Axis) : Source × ℕ × ℕ → Source × ℕ × ℕ :=
  fun (s,i,j) => (s,(a.advance i j).1,(a.advance i j).2)

private theorem Formula.atoms_add (u v : Formula) : (u+v).atoms = u.atoms ++ v.atoms := rfl
private theorem Formula.atoms_mul (u v : Formula) : (u*v).atoms = u.atoms ++ v.atoms := rfl
private theorem Formula.atoms_pow (u : Formula) (n : ℕ) : (u^n).atoms = u.atoms := rfl
private theorem Formula.atoms_neg (u : Formula) : (-u).atoms = u.atoms := rfl
private theorem Formula.atoms_integer (n : ℤ) : (Formula.integer n).atoms = [] := rfl
private theorem Formula.atoms_ofNat (n : ℕ) : (OfNat.ofNat (α := Formula) n).atoms = [] := rfl

/-- Formal differentiation only reuses an input or advances its derivative
index by one in the chosen direction. -/
theorem Formula.partial_atoms (f : Formula) (a : Axis) :
    (f.partial a).atoms ⊆ f.atoms ++ f.atoms.map a.advanceAtom := by
  intro v h
  induction f with
  | integer _ | imaginary _ => cases h
  | source s i j =>
    simp only [Formula.partial, Formula.atoms, List.mem_singleton] at h
    subst v
    exact List.mem_append_right _ (List.mem_map.mpr ⟨(s,i,j),by simp [Formula.atoms],rfl⟩)
  | neg u hu => exact hu h
  | add u w hu hw =>
    simp only [Formula.partial, Formula.atoms_add, Formula.atoms, List.mem_append, List.map_append] at h ⊢
    rcases h with h|h
    · rcases List.mem_append.mp (hu h) with h|h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · rcases List.mem_append.mp (hw h) with h|h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  | mul u w hu hw =>
    simp only [Formula.partial, Formula.atoms_add, Formula.atoms_mul, Formula.atoms,
      List.mem_append, List.map_append] at h ⊢
    rcases h with ((h|h)|(h|h))
    · rcases List.mem_append.mp (hu h) with h|h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · rcases List.mem_append.mp (hw h) with h|h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  | pow u n hu =>
    cases n with
    | zero => cases h
    | succ n =>
      simp only [Formula.partial, Formula.atoms_mul, Formula.atoms_pow, Formula.atoms_integer,
        List.nil_append, List.mem_append, Formula.atoms] at h
      exact h.elim (List.mem_append_left _) hu

/-- Slope data up to one order higher suffice after taking a formal partial.
Any coordinate-independent source stays absent under differentiation. -/
theorem Formula.atomBudget_partial (f : Formula) (a : Axis) (n : ℕ) (allowed : Source → Prop)
    (h : ∀ s i j, (s,i,j) ∈ f.atoms → allowed s ∧ (s = .slope → i ≤ n)) :
    ∀ s i j, (s,i,j) ∈ (f.partial a).atoms → allowed s ∧ (s = .slope → i ≤ n+1) := by
  intro s i j e
  rcases List.mem_append.mp (f.partial_atoms a e) with ha|ha
  · exact ⟨(h _ _ _ ha).1,fun hs => ((h _ _ _ ha).2 hs).trans (Nat.le_succ _)⟩
  · obtain ⟨⟨u,p,q⟩,hu,he⟩ := List.mem_map.mp ha
    cases a <;> simp only [Axis.advanceAtom, Axis.advance, Prod.mk.injEq] at he
    · rcases he with ⟨rfl,rfl,rfl⟩
      exact ⟨(h _ _ _ hu).1,fun hs => Nat.succ_le_succ ((h _ _ _ hu).2 hs)⟩
    · rcases he with ⟨rfl,rfl,rfl⟩
      exact ⟨(h _ _ _ hu).1,fun hs => ((h _ _ _ hu).2 hs).trans (Nat.le_succ _)⟩

private theorem singleton (v : Tuple Tensor [C3]) : v = .cons (v.get .here) .nil := by
  cases v with
  | cons u tail =>
    cases tail
    rfl

private theorem vec_eta (p : Coord [3]) : vecCoord (p 0) = p := by
  funext j
  have h : j = 0 := Fin.eq_zero (show Fin 1 from j)
  subst j
  rfl

attribute [local irreducible] evaluate Formula.mixed in
/-- Decode all six directions of the finite reduced chart jet from its
input atoms and static differentiation orders. -/
theorem chartJet_eval (f : Fin 3 → Formula) (inputs : Source → ℕ → ℕ → TensorMap Γ [C0])
    (q : Tuple Tensor Γ) (v : AtomValues)
    (h : ∀ (a b : ℕ) (i : Fin 3), (a,b) ∈ [(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)] →
      ∀ s d e, (s,d,e) ∈ ((f i).mixed a b).atoms →
        ((inputs s d e).eval q).get .here (fun j => Fin.elim0 j) = v s d e) :
    let out (a b : ℕ) : Tensor C3 := fun p => ((f (p 0)).mixed a b).value v
    (chartJet f inputs).eval q = .cons (out 0 0) (.cons (out 1 0) (.cons (out 0 1)
      (.cons (out 2 0) (.cons (out 1 1) (.cons (out 0 2) .nil))))) := by
  intro out
  have ev (a b : ℕ) (hab : (a,b) ∈ [(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)]) :
      ((evaluate f inputs a b).eval q) = .cons (out a b) .nil := by
    rw [singleton ((evaluate f inputs a b).eval q)]
    congr 1
    funext p
    have e := (evaluate_eval f inputs a b q (p 0)).trans
      (((f (p 0)).mixed a b).value_congr (h a b (p 0) hab))
    rw [vec_eta p] at e
    exact e
  unfold chartJet
  simp only [TensorMap.pairMaps_eval, ev 0 0 (by simp), ev 1 0 (by simp), ev 0 1 (by simp),
    ev 2 0 (by simp), ev 1 1 (by simp), ev 0 2 (by simp)]
  rfl

end
end AlpogeBuckmaster.Translation.ReducedJet
