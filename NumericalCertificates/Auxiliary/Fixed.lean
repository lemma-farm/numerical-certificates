import NumericalCertificates.Auxiliary.Shared

set_option autoImplicit false

/-! Composition over a fixed probe signature and one shared witness. -/

namespace NumericalCertificates.Auxiliary

open NumericalCertificates TensorMap
open scoped List

private inductive Embedding : List TensorTy → List TensorTy → Type where
  | nil : Embedding [] []
  | skip {U T : List TensorTy} (t : TensorTy) : Embedding U T → Embedding U (t :: T)
  | keep {U T : List TensorTy} (t : TensorTy) : Embedding U T → Embedding (t :: U) (t :: T)

variable {P : TensorTy} {T U : List TensorTy}

private def emptyEmbedding : (T : List TensorTy) → Embedding [] T
  | [] => .nil
  | t :: ts => .skip t (emptyEmbedding ts)

private def findEmbedding : (T U : List TensorTy) → Option (Embedding U T)
  | ts, [] => some (emptyEmbedding ts)
  | [], _ :: _ => none
  | t :: ts, u :: us =>
    if h : u = t then by
      subst u
      exact (findEmbedding ts us).map (Embedding.keep t)
    else (findEmbedding ts (u :: us)).map (Embedding.skip t)

private theorem Embedding.sublist (e : Embedding U T) : U <+ T := by
  induction e with
  | nil => exact .slnil
  | skip t _ ih => exact ih.cons t
  | keep t _ ih => exact ih.cons_cons t

private theorem findEmbedding_exists (h : U <+ T) : ∃ e, findEmbedding T U = some e := by
  induction T generalizing U with
  | nil =>
    have := List.eq_nil_of_sublist_nil h
    subst U
    exact ⟨.nil, rfl⟩
  | cons t ts ih =>
    cases U with
    | nil => exact ⟨emptyEmbedding (t :: ts), rfl⟩
    | cons u us =>
      by_cases he : u = t
      · subst u
        obtain ⟨e, hf⟩ := ih (List.cons_sublist_cons.mp h)
        exact ⟨.keep t e, by simp [findEmbedding, hf]⟩
      · have ht : u :: us <+ ts := by
          rcases List.sublist_cons_iff.mp h with hs | ⟨l, hl, _⟩
          · exact hs
          · exact (he (List.cons.inj hl).1).elim
        obtain ⟨e, hf⟩ := ih ht
        exact ⟨.skip t e, by simp [findEmbedding, he, hf]⟩

private def Embedding.refs {U T : List TensorTy} : Embedding U T → Tuple (Slot T) U
  | .nil => .nil
  | .skip _ e => renameRefs (fun i => .next i) e.refs
  | .keep _ e => .cons .here (renameRefs (fun i => .next i) e.refs)

private noncomputable def zeroTensor : (t : TensorTy) → Tensor t
  | ⟨.int, _⟩ => fun _ => 0
  | ⟨.real, _⟩ => fun _ => 0
  | ⟨.complex, _⟩ => fun _ => 0

private noncomputable def Embedding.fill {U T : List TensorTy} : Embedding U T → Tuple Tensor U → Tuple Tensor T
  | .nil, _ => .nil
  | .skip t e, x => .cons (zeroTensor t) (e.fill x)
  | .keep _ e, .cons v x => .cons v (e.fill x)

private theorem Embedding.select_fill (e : Embedding U T) (x : Tuple Tensor U) :
    selectTensors (e.fill x) e.refs = x := by
  induction e with
  | nil => cases x; rfl
  | skip t e ih =>
    simp only [Embedding.refs, Embedding.fill]
    rw [selected_rename (fun i => .next i) (e.fill x) _ (fun _ => rfl), ih]
  | keep t e ih =>
    cases x with
    | cons v x =>
      simp only [Embedding.refs, Embedding.fill, selectTensors, Tuple.get]
      rw [selected_rename (fun i => .next i) (e.fill x) (.cons v (e.fill x)) (fun _ => rfl), ih]

private abbrev R0 : TensorTy := ⟨.real, []⟩

private def rejected (T : List TensorTy) : Clause P T where
  parameter := P
  inputs := []
  certificate :=
    { premise := ⟨[], .ret .nil⟩
      conclusion := ⟨[[]], tensorMap [_p] =>
        letTensor residual : R0 := ∑ᵀ over [] => 0;
        yieldTensors [residual]⟩ }
  project := .ret (.cons .here .nil)

private theorem rejected_holdsAt (p : Tensor P) (x : Tuple Tensor T) :
    ¬ (rejected T).HoldsAt p x := by
  intro h
  have hn := (h trivial).1 (fun i => Fin.elim0 i)
  change 0 < ((0 : ℤ) : ℝ) at hn
  simp at hn

private def embedClause (o : Obligation P) (e : Embedding o.inputs T) : Clause P T where
  parameter := o.parameter
  inputs := o.inputs
  certificate := o.claim
  project :=
    pairMaps (pipeMaps (.ret (.cons .here .nil)) o.witnessMap)
      (.ret (renameRefs (fun i => .next i) e.refs))

private theorem embedClause_holdsAt (o : Obligation P) (e : Embedding o.inputs T)
    (p : Tensor P) (x : Tuple Tensor T) :
    (embedClause o e).HoldsAt p x ↔
      (o.claim.premise.Mem (o.witness p) (selectTensors x e.refs) →
        o.claim.conclusion.Mem (o.witness p) (selectTensors x e.refs)) := by
  unfold embedClause Clause.HoldsAt Obligation.witness
  simp only [pairMaps_eval, pipeMaps_eval, TensorMap.eval, selectTensors, Tuple.get]
  rw [selected_rename (fun i => .next i) x (.cons p x) (fun _ => rfl)]
  cases o.witnessMap.eval (.cons p .nil) with
  | cons w tail => cases tail; rfl

private def fixedClause (T : List TensorTy) (o : Obligation P) : Clause P T :=
  match findEmbedding T o.inputs with
  | some e => embedClause o e
  | none => rejected T

private theorem fixedClause_holds_iff (o : Obligation P) (p : Tensor P) :
    (∀ x : Tuple Tensor T, (fixedClause T o).HoldsAt p x) ↔ o.inputs <+ T ∧ o.HoldsAt p := by
  unfold fixedClause
  cases h : findEmbedding T o.inputs with
  | none =>
    constructor
    · intro hx
      exact (rejected_holdsAt p _ (hx ((emptyEmbedding T).fill .nil))).elim
    · intro hs
      obtain ⟨e, he⟩ := findEmbedding_exists hs.1
      simp [h] at he
  | some e =>
    constructor
    · intro hx
      refine ⟨e.sublist, fun y => ?_⟩
      simpa only [e.select_fill] using
        (embedClause_holdsAt o e p (e.fill y)).mp (hx (e.fill y))
    · intro hs x
      exact (embedClause_holdsAt o e p x).mpr (hs.2 _)

/-- Compose obligations while reusing one fixed probe signature for all clauses.
Each obligation gets an ordered sublist of the probes. Unsupported obligations fail. -/
@[irreducible] def fixedContract (T : List TensorTy) (os : List (Obligation P)) : Certificate P T :=
  allCertificate (os.map (fixedClause T))

/-- The exact fixed-witness condition, including support for every local probe signature. -/
theorem fixedContract_holds_iff_supported (T : List TensorTy) (os : List (Obligation P)) (p : Tensor P) :
    (∀ x, (fixedContract T os).premise.Mem p x → (fixedContract T os).conclusion.Mem p x) ↔
      ∀ o ∈ os, o.inputs <+ T ∧ o.HoldsAt p := by
  unfold fixedContract
  rw [allCertificate_holds_iff, List.forall_mem_map]
  exact forall_congr' (fun o => imp_congr_right (fun _ => fixedClause_holds_iff o p))

theorem fixedContract_holds_imp (T : List TensorTy) (os : List (Obligation P)) (p : Tensor P)
    (h : ∀ x, (fixedContract T os).premise.Mem p x → (fixedContract T os).conclusion.Mem p x) :
    ∀ o ∈ os, o.HoldsAt p :=
  fun o ho => ((fixedContract_holds_iff_supported T os p).mp h o ho).2

theorem fixedContract_holds_iff (T : List TensorTy) (os : List (Obligation P)) (p : Tensor P)
    (hs : ∀ o ∈ os, o.inputs <+ T) :
    (∀ x, (fixedContract T os).premise.Mem p x → (fixedContract T os).conclusion.Mem p x) ↔
      ∀ o ∈ os, o.HoldsAt p :=
  ⟨fixedContract_holds_imp T os p,
    fun h => (fixedContract_holds_iff_supported T os p).mpr (fun o ho => ⟨hs o ho, h o ho⟩)⟩

theorem fixedContract_valid_imp {os : List (Obligation P)}
    (h : (fixedContract T os).Valid) : ∃ p : Tensor P, ∀ o ∈ os, o.HoldsAt p := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fixedContract_holds_imp T os p hp⟩

theorem fixedContract_valid_iff (T : List TensorTy) (os : List (Obligation P))
    (hs : ∀ o ∈ os, o.inputs <+ T) :
    (fixedContract T os).Valid ↔ ∃ p : Tensor P, ∀ o ∈ os, o.HoldsAt p :=
  exists_congr (fun p => fixedContract_holds_iff T os p hs)

theorem fixedContract_valid_of_holds (T : List TensorTy) (os : List (Obligation P)) (p : Tensor P)
    (hs : ∀ o ∈ os, o.inputs <+ T) (h : ∀ o ∈ os, o.HoldsAt p) : (fixedContract T os).Valid :=
  (fixedContract_valid_iff T os hs).mpr ⟨p, h⟩

end NumericalCertificates.Auxiliary
