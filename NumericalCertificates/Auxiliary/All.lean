import NumericalCertificates.Auxiliary.Compose

set_option autoImplicit false

/-! Compose heterogeneous inclusions over one shared witness and probe signature. -/

namespace NumericalCertificates.Auxiliary

open NumericalCertificates TensorMap
open scoped BigOperators

variable {P : TensorTy} {T Γ : List TensorTy}

private abbrev R0 : TensorTy := ⟨.real, []⟩
private abbrev sig (ss : List Shape) := ss.map fun s => (⟨.real, s⟩ : TensorTy)

/-- A local certificate and the tensor program extracting its witness and probes
from the shared witness and global probes. -/
structure Clause (P : TensorTy) (T : List TensorTy) where
  parameter : TensorTy
  inputs : List TensorTy
  certificate : Certificate parameter inputs
  project : TensorMap (P :: T) (parameter :: inputs)

/-- The local implication on the projected witness and probes. -/
def Clause.HoldsAt (cl : Clause P T) (p : Tensor P) (x : Tuple Tensor T) : Prop :=
  match cl.project.eval (.cons p x) with
  | .cons w tests => cl.certificate.premise.Mem w tests → cl.certificate.conclusion.Mem w tests

private def bad {V : Kind → Type} (x : Expr V .real) : Expr V .real :=
  1 - (x + x.magnitude) / (2 * x.magnitude)

private theorem bad_eval {V : Kind → Type} (x : Expr V .real)
    (env : ∀ {k}, V k → Scalar k) : (bad x).eval env = if 0 < x.eval env then 0 else 1 := by
  change (1 : ℤ) - (x.eval env + Real.sqrt ((x.eval env) ^ 2)) /
    ((2 : ℤ) * Real.sqrt ((x.eval env) ^ 2)) = _
  push_cast
  rw [Real.sqrt_sq_eq_abs]
  by_cases hx : 0 < x.eval env
  · rw [ite_eq_left hx, abs_of_pos hx, ← two_mul, div_self (mul_ne_zero two_ne_zero hx.ne')]
    simp
  · rw [ite_eq_right hx, abs_of_nonpos (le_of_not_gt hx), add_neg_cancel, zero_div, sub_zero]

private def slots : (ts : List TensorTy) → Tuple (Slot ts) ts
  | [] => .nil
  | _ :: ts => .cons .here (renameRefs (fun i => .next i) (slots ts))

private theorem select_slots (env : Tuple Tensor Γ) : selectTensors env (slots Γ) = env := by
  induction env with
  | nil => rfl
  | cons v rest ih =>
    change Tuple.cons v (selectTensors (.cons v rest) (renameRefs (fun i => .next i) (slots _))) = _
    rw [selected_rename _ rest (.cons v rest) (fun _ => rfl), ih]

private def addScalar (a b : Slot Γ R0) : Step Γ R0 :=
  ∑ᵀ over [a, b] => a + b

private def sumBad {Γ : List TensorTy} : (ss : List Shape) →
    Tuple (Slot Γ) (sig ss) → Slot Γ R0 → TensorMap Γ [R0]
  | [], _, acc => .ret (.cons acc .nil)
  | _ :: ss, .cons v vs, acc =>
    .bind (.sum (.cons v .nil) (bad (.var (.entry .here))))
      (.bind (addScalar .here (.next acc))
        (sumBad ss (renameRefs (fun i => .next (.next i)) vs) .here))

private def countBad (ss : List Shape) : TensorMap (sig ss) [R0] :=
  .bind (.sum (out := R0) .nil 0) (sumBad ss (renameRefs (fun i => .next i) (slots (sig ss))) .here)

private noncomputable def badCount : (ss : List Shape) → Tuple Tensor (sig ss) → ℝ
  | [], _ => 0
  | _ :: ss, .cons v vs => (∑ i, if 0 < v i then 0 else 1) + badCount ss vs

private instance : Unique (Coord []) where
  default := fun i => Fin.elim0 i
  uniq _ := by
    funext j
    exact Fin.elim0 j

private abbrev coord0 : Coord [] := default

private theorem addScalar_eval (env : Tuple Tensor Γ) (a b : Slot Γ R0) (i : Coord []) :
    (addScalar a b).eval env i = env.get a coord0 + env.get b coord0 := by
  change (∑ x : Coord [], ∑ y : Coord [], (env.get a x + env.get b y)) = _
  simp only [Fintype.sum_unique]

private theorem sumBad_eval (ss : List Shape) (refs : Tuple (Slot Γ) (sig ss))
    (acc : Slot Γ R0) (env : Tuple Tensor Γ) :
    ((sumBad ss refs acc).eval env).get .here coord0 =
      badCount ss (selectTensors env refs) + env.get acc coord0 := by
  induction ss generalizing Γ with
  | nil => simp [sumBad, TensorMap.eval, selectTensors, Tuple.get, badCount]
  | cons s ss ih =>
    cases refs with
    | cons v vs =>
      let step : Step Γ R0 := .sum (.cons v .nil) (bad (.var (.entry .here)))
      change ((sumBad ss (renameRefs (fun i => .next (.next i)) vs) .here).eval
        (.cons ((addScalar .here (.next acc)).eval (.cons (step.eval env) env))
          (.cons (step.eval env) env))).get .here coord0 =
        (∑ i : Coord s, if 0 < env.get v i then 0 else 1) +
          badCount ss (selectTensors env vs) + env.get acc coord0
      rw [ih, selected_rename (fun i => .next (.next i)) env _ (fun _ => rfl)]
      change _ + (addScalar .here (.next acc)).eval (.cons (step.eval env) env) coord0 = _
      rw [addScalar_eval]
      have hstep : step.eval env coord0 = ∑ i : Coord s, if 0 < env.get v i then 0 else 1 := by
        simp only [step, Step.eval]
        change (∑ i : Coord s, (bad _).eval _) = _
        simp only [bad_eval]
        rfl
      change _ + (step.eval env coord0 + env.get acc coord0) = _
      rw [hstep, add_left_comm, add_assoc]

private theorem countBad_eval (ss : List Shape) (env : Tuple Tensor (sig ss)) :
    ((countBad ss).eval env).get .here coord0 = badCount ss env := by
  unfold countBad
  rw [TensorMap.eval, sumBad_eval, selected_rename (fun i => .next i) env _ (fun _ => rfl), select_slots]
  change badCount ss env + ((0 : ℤ) : ℝ) = _
  simp

private theorem badCount_spec (ss : List Shape) (env : Tuple Tensor (sig ss)) :
    0 ≤ badCount ss env ∧ (badCount ss env = 0 ↔ allPositive ss env) := by
  classical
  induction ss with
  | nil => simp [badCount, allPositive]
  | cons s ss ih =>
    cases env with
    | cons v vs =>
      let f : Coord s → ℝ := fun i => if 0 < v i then 0 else 1
      have hf (i : Coord s) : 0 ≤ f i := by unfold f; split <;> simp
      obtain ⟨hn, he⟩ := ih vs
      have hs : 0 ≤ ∑ i, f i := Finset.sum_nonneg fun i _ => hf i
      change 0 ≤ (∑ i, f i) + badCount ss vs ∧
        ((∑ i, f i) + badCount ss vs = 0 ↔ (∀ i, 0 < v i) ∧ allPositive ss vs)
      refine ⟨add_nonneg hs hn, ?_⟩
      rw [add_eq_zero_iff_of_nonneg hs hn, he, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hf i)]
      simp [f]

private def implicationResidual : TensorMap [R0, R0] [R0] :=
  tensorMap [premiseBad, conclusionBad] =>
    letTensor residual : R0 := ∑ᵀ over [premiseBad, conclusionBad] =>
      premiseBad + bad conclusionBad;
    yieldTensors [residual]

private theorem implicationResidual_eval (u v : Tensor R0) :
    ((implicationResidual.eval (.cons u (.cons v .nil))).get .here coord0) =
      u coord0 + (if 0 < v coord0 then 0 else 1) := by
  have h : implicationResidual =
      .bind (.sum (out := R0) (.cons .here (.cons (.next .here) .nil))
        (.add (.var (.entry .here)) (bad (.var (.entry (.next .here))))))
        (.ret (.cons .here .nil)) := rfl
  rw [h]
  simp only [TensorMap.eval, Step.eval, Expr.eval, bad_eval]
  change (∑ i : Coord [], ∑ j : Coord [], (u i + (if 0 < v j then 0 else 1))) = _
  simp only [Fintype.sum_unique]

private def Clause.region (cl : Clause P T) : Region P T :=
  ⟨[[]], pipeMaps
    (pipeMaps cl.project (pairMaps
      (pipeMaps cl.certificate.premise.residuals (countBad cl.certificate.premise.shapes))
      (pipeMaps cl.certificate.conclusion.residuals (countBad cl.certificate.conclusion.shapes))))
    implicationResidual⟩

private theorem Clause.region_mem (cl : Clause P T) (p : Tensor P) (x : Tuple Tensor T) :
    cl.region.Mem p x ↔ cl.HoldsAt p x := by
  unfold Region.Mem Clause.region Clause.HoldsAt
  simp only [pipeMaps_eval, pairMaps_eval]
  cases cl.project.eval (.cons p x) with
  | cons w tests =>
    let a := cl.certificate.premise
    let b := cl.certificate.conclusion
    let av := a.residuals.eval (.cons w tests)
    let bv := b.residuals.eval (.cons w tests)
    let ac := (countBad a.shapes).eval av
    let bc := (countBad b.shapes).eval bv
    have output (ys : Tuple Tensor [R0]) :
        allPositive [[]] ys ↔ 0 < ys.get .here coord0 := by
      cases ys with
      | cons y ys =>
        exact ⟨fun h => h.1 coord0, fun h => ⟨fun i => Subsingleton.elim coord0 i ▸ h, trivial⟩⟩
    change allPositive [[]] (implicationResidual.eval (ac.append bc)) ↔
      allPositive a.shapes av → allPositive b.shapes bv
    rw [output]
    have eval :
        (implicationResidual.eval (ac.append bc)).get .here coord0 =
          ac.get .here coord0 + (if 0 < bc.get .here coord0 then 0 else 1) := by
      cases ac with
      | cons u us =>
        cases us
        cases bc with
        | cons v vs =>
          cases vs
          exact implicationResidual_eval u v
    rw [eval]
    dsimp only [ac, bc]
    rw [countBad_eval, countBad_eval]
    obtain ⟨ha, pa⟩ := badCount_spec a.shapes av
    obtain ⟨hb, pb⟩ := badCount_spec b.shapes bv
    rw [← pa, ← pb]
    by_cases h : 0 < badCount b.shapes bv
    · rw [ite_eq_left h, add_zero]
      exact ⟨fun hp ha => (hp.ne' ha).elim, fun hi => lt_of_le_of_ne ha (fun h0 => h.ne' (hi h0.symm))⟩
    · rw [ite_eq_right h]
      exact iff_of_true (add_pos_of_nonneg_of_pos ha zero_lt_one) (fun _ => le_antisymm (le_of_not_gt h) hb)

private def unrestricted : Region P T := ⟨[], .ret .nil⟩

private def allRegions (clauses : List (Clause P T)) : Region P T :=
  clauses.foldr (fun cl rest => cl.region.inter rest) unrestricted

/-- A certificate asserting every local implication at the same witness and global probes. -/
def allCertificate (clauses : List (Clause P T)) : Certificate P T :=
  ⟨unrestricted, allRegions clauses⟩

private theorem allRegions_mem (clauses : List (Clause P T)) (p : Tensor P)
    (x : Tuple Tensor T) : (allRegions clauses).Mem p x ↔ ∀ cl ∈ clauses, cl.HoldsAt p x := by
  induction clauses with
  | nil => simp [allRegions, unrestricted, Region.Mem, allPositive]
  | cons cl rest ih =>
    change (cl.region.inter (allRegions rest)).Mem p x ↔ _
    rw [Region.inter_mem, cl.region_mem, ih]
    simp

theorem allCertificate_holds_iff (clauses : List (Clause P T)) (p : Tensor P) :
    (∀ x, (allCertificate clauses).premise.Mem p x → (allCertificate clauses).conclusion.Mem p x) ↔
      ∀ cl ∈ clauses, ∀ x, cl.HoldsAt p x := by
  constructor
  · intro h cl hcl x
    exact (allRegions_mem clauses p x).mp (h x trivial) cl hcl
  · intro h x _
    exact (allRegions_mem clauses p x).mpr fun cl hcl => h cl hcl x

theorem allCertificate_valid_iff (clauses : List (Clause P T)) :
    (allCertificate clauses).Valid ↔ ∃ p : Tensor P, ∀ cl ∈ clauses, ∀ x, cl.HoldsAt p x := by
  exact exists_congr (allCertificate_holds_iff clauses)

end NumericalCertificates.Auxiliary
