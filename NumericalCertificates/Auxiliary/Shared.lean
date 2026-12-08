import NumericalCertificates.Auxiliary.All

set_option autoImplicit false

/-! Composition over one witness with independent probes for each local claim. -/

namespace NumericalCertificates.Auxiliary

open NumericalCertificates TensorMap

variable {P : TensorTy} {Γ Δ : List TensorTy}

private def allRefs : (ts : List TensorTy) → Tuple (Slot ts) ts
  | [] => .nil
  | _ :: ts => .cons .here (renameRefs (fun i => .next i) (allRefs ts))

private theorem select_allRefs (env : Tuple Tensor Γ) : selectTensors env (allRefs Γ) = env := by
  induction env with
  | nil => rfl
  | cons v rest ih =>
    change Tuple.cons v (selectTensors (.cons v rest) (renameRefs (fun i => .next i) (allRefs _))) = _
    rw [selected_rename _ rest (.cons v rest) (fun _ => rfl), ih]

private def leftSlot (extra : List TensorTy) {ts : List TensorTy} : Ren ts (ts ++ extra)
  | _, .here => .here
  | _, .next i => .next (leftSlot extra i)

private def rightSlot (left : List TensorTy) : Ren Δ (left ++ Δ) :=
  match left with
  | [] => fun i => i
  | _ :: ts => fun i => .next (rightSlot ts i)

private theorem append_get_left (xs : Tuple Tensor Γ) (ys : Tuple Tensor Δ) :
    ∀ {t} (i : Slot Γ t), (xs.append ys).get (leftSlot Δ i) = xs.get i := by
  induction xs with
  | nil => intro t i; cases i
  | cons v tail ih =>
    intro t i
    cases i with
    | here => rfl
    | next i => exact ih i

private theorem append_get_right (xs : Tuple Tensor Γ) (ys : Tuple Tensor Δ) :
    ∀ {t} (i : Slot Δ t), (xs.append ys).get (rightSlot Γ i) = ys.get i := by
  induction xs with
  | nil => intros; rfl
  | cons v tail ih => exact ih

private theorem exists_append (ts : List TensorTy) (ys : Tuple Tensor (ts ++ Δ)) :
    ∃ xs : Tuple Tensor ts, ∃ zs : Tuple Tensor Δ, xs.append zs = ys := by
  induction ts with
  | nil => exact ⟨.nil, ys, rfl⟩
  | cons t ts ih =>
    cases ys with
    | cons y ys =>
      obtain ⟨xs, zs, rfl⟩ := ih ys
      exact ⟨.cons y xs, zs, rfl⟩

private noncomputable def someTests : (ts : List TensorTy) → Tuple Tensor ts
  | [] => .nil
  | ⟨.int, _⟩ :: ts => .cons (fun _ => 0) (someTests ts)
  | ⟨.real, _⟩ :: ts => .cons (fun _ => 0) (someTests ts)
  | ⟨.complex, _⟩ :: ts => .cons (fun _ => 0) (someTests ts)

/-- A local certificate whose witness is computed solely from the shared witness. -/
structure Obligation (P : TensorTy) where
  parameter : TensorTy
  inputs : List TensorTy
  claim : Certificate parameter inputs
  witnessMap : TensorMap [P] [parameter]

/-- Evaluate the local witness projection at a fixed shared witness. -/
noncomputable def Obligation.witness (o : Obligation P) (p : Tensor P) : Tensor o.parameter :=
  (o.witnessMap.eval (.cons p .nil)).get .here

/-- Inclusion at the projected witness for every choice of local probes. -/
def Obligation.HoldsAt (o : Obligation P) (p : Tensor P) : Prop :=
  ∀ x, o.claim.premise.Mem (o.witness p) x → o.claim.conclusion.Mem (o.witness p) x

private def Obligation.asClause (o : Obligation P) : Clause P o.inputs where
  parameter := o.parameter
  inputs := o.inputs
  certificate := o.claim
  project :=
    pairMaps (pipeMaps (.ret (.cons .here .nil)) o.witnessMap)
      (.ret (renameRefs (fun i => .next i) (allRefs o.inputs)))

private theorem Obligation.asClause_holdsAt (o : Obligation P) (p : Tensor P)
    (x : Tuple Tensor o.inputs) :
    o.asClause.HoldsAt p x ↔
      (o.claim.premise.Mem (o.witness p) x → o.claim.conclusion.Mem (o.witness p) x) := by
  unfold Obligation.asClause Clause.HoldsAt Obligation.witness
  simp only [pairMaps_eval, pipeMaps_eval, TensorMap.eval, selectTensors, Tuple.get]
  rw [selected_rename (fun i => .next i) x (.cons p x) (fun _ => rfl), select_allRefs]
  cases o.witnessMap.eval (.cons p .nil) with
  | cons w tail => cases tail; rfl

private def Clause.reindex (cl : Clause P Γ) (r : Ren Γ Δ) : Clause P Δ where
  parameter := cl.parameter
  inputs := cl.inputs
  certificate := cl.certificate
  project := pipeMaps (.ret (.cons .here (renameRefs (fun i => .next (r i)) (allRefs Γ)))) cl.project

private theorem Clause.reindex_holdsAt (cl : Clause P Γ) (r : Ren Γ Δ) (p : Tensor P)
    (xs : Tuple Tensor Γ) (ys : Tuple Tensor Δ)
    (h : ∀ {t} (i : Slot Γ t), ys.get (r i) = xs.get i) :
    (cl.reindex r).HoldsAt p ys ↔ cl.HoldsAt p xs := by
  unfold Clause.reindex Clause.HoldsAt
  simp only [pipeMaps_eval, TensorMap.eval, selectTensors, Tuple.get]
  rw [selected_rename (fun i => .next (r i)) xs (.cons p ys) h, select_allRefs]
  cases cl.project.eval (.cons p xs)
  rfl

/-- Each obligation contributes its own ordered probe signature. -/
def tests (os : List (Obligation P)) : List TensorTy := os.flatMap Obligation.inputs

private def separatedClauses : (os : List (Obligation P)) → List (Clause P (tests os))
  | [] => []
  | o :: os =>
    o.asClause.reindex (leftSlot (tests os)) ::
      (separatedClauses os).map (fun c => c.reindex (rightSlot o.inputs))

private theorem separatedClauses_split (o : Obligation P) (os : List (Obligation P)) (p : Tensor P)
    (xs : Tuple Tensor o.inputs) (ys : Tuple Tensor (tests os)) :
    (∀ c ∈ separatedClauses (o :: os), c.HoldsAt p (xs.append ys)) ↔
      (o.claim.premise.Mem (o.witness p) xs → o.claim.conclusion.Mem (o.witness p) xs) ∧
        ∀ c ∈ separatedClauses os, c.HoldsAt p ys := by
  rw [separatedClauses, List.forall_mem_cons, List.forall_mem_map]
  apply and_congr
  · exact (Clause.reindex_holdsAt _ _ p xs _ (append_get_left xs ys)).trans
      (o.asClause_holdsAt p xs)
  · apply forall_congr'
    intro c
    apply imp_congr_right
    intro _
    exact Clause.reindex_holdsAt _ _ p ys _ (append_get_right xs ys)

private theorem separatedClauses_holds_iff (os : List (Obligation P)) (p : Tensor P) :
    (∀ c ∈ separatedClauses os, ∀ x, c.HoldsAt p x) ↔ ∀ o ∈ os, o.HoldsAt p := by
  induction os with
  | nil => simp [separatedClauses]
  | cons o os ih =>
    constructor
    · intro h q hq
      rcases List.mem_cons.mp hq with eq | hq
      · subst q
        intro x
        exact ((separatedClauses_split o os p x (someTests (tests os))).mp
          (fun c hc => h c hc _)).1
      · apply ih.mp _ q hq
        intro c hc y
        exact ((separatedClauses_split o os p (someTests o.inputs) y).mp
          (fun cl hcl => h cl hcl _)).2 c hc
    · intro h c hc z
      obtain ⟨x, y, rfl⟩ := exists_append o.inputs z
      exact (separatedClauses_split o os p x y).mpr
        ⟨h o (List.mem_cons_self) x,
          fun d hd => ih.mpr (fun q hq => h q (List.mem_cons_of_mem _ hq)) d hd y⟩ c hc

/-- One certificate with a shared witness and independent local probes. -/
def contract (os : List (Obligation P)) : Certificate P (tests os) :=
  allCertificate (separatedClauses os)

theorem contract_holds_iff (os : List (Obligation P)) (p : Tensor P) :
    (∀ x, (contract os).premise.Mem p x → (contract os).conclusion.Mem p x) ↔
      ∀ o ∈ os, o.HoldsAt p :=
  (allCertificate_holds_iff (separatedClauses os) p).trans (separatedClauses_holds_iff os p)

theorem contract_valid_iff (os : List (Obligation P)) :
    (contract os).Valid ↔ ∃ p : Tensor P, ∀ o ∈ os, o.HoldsAt p :=
  exists_congr (contract_holds_iff os)

end NumericalCertificates.Auxiliary
