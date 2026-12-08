import NumericalCertificates.Auxiliary.Shared

set_option autoImplicit false

/-! Check one local certificate at every slice of a time-indexed tensor. -/

namespace NumericalCertificates.Auxiliary

open NumericalCertificates TensorMap
open scoped BigOperators

variable {P p : TensorTy} {ts Γ : List TensorTy} {n : Nat} {s : Shape}

/-- The leading axis of a batch indexes time. -/
abbrev TimeTy (n : Nat) (p : TensorTy) : TensorTy := ⟨p.kind, n :: p.shape⟩

/-- A scalar integer input chooses the time slice. -/
abbrev TimeProbe : TensorTy := ⟨.int, []⟩

/-- Prefix a spatial coordinate with its time index. -/
def timeCoord (i : Fin n) (x : Coord s) : Coord (n :: s) :=
  Fin.cases i x

/-- The mathematical denotation of reading one slice. -/
def timeSlice (w : Tensor (TimeTy n p)) (i : Fin n) : Tensor p :=
  fun x => w (timeCoord i x)

private theorem eq_timeCoord_iff (src : Coord (n :: s)) (i : Fin n) (out : Coord s) :
    src = timeCoord i out ↔ src 0 = i ∧ ∀ a : Fin s.length, src a.succ = out a := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩
  · rintro ⟨h0, hs⟩
    funext a
    exact Fin.cases h0 hs a

private instance : Unique (Coord []) where
  default := fun i => Fin.elim0 i
  uniq _ := by
    funext i
    exact Fin.elim0 i

private abbrev R0 : TensorTy := ⟨.real, []⟩
private abbrev SliceVar (n : Nat) (p : TensorTy) := Variable p.shape [TimeTy n p, TimeProbe]

private def axisProduct {V : Kind → Type} {A : Type} (axes : List A)
    (source output : A → Expr V .int) : Expr V .int :=
  axes.foldr (fun a z => Expr.delta (source a - output a) * z) 1

private theorem axisProduct_eval {V : Kind → Type} {A : Type} (axes : List A)
    (source output : A → Expr V .int) (env : ∀ {k}, V k → Scalar k) :
    (axisProduct axes source output).eval env =
      if ∀ a ∈ axes, (source a).eval env = (output a).eval env then 1 else 0 := by
  classical
  induction axes with
  | nil => simp [axisProduct, Expr.eval]
  | cons a tail ih =>
    change ((Expr.delta (source a - output a)).eval env : ℤ) *
      (axisProduct tail source output).eval env = _
    have head : (Expr.delta (source a - output a)).eval env =
        if (source a).eval env = (output a).eval env then 1 else 0 := by
      change (if (source a).eval env - (output a).eval env = 0 then 1 else 0) = _
      simp only [sub_eq_zero]
    rw [head, ih]
    simp only [List.forall_mem_cons]
    split_ifs <;> simp_all

private def timeFactor (n : Nat) (p : TensorTy) : Expr (SliceVar n p) .int :=
  Expr.delta (.var (.inputAxis .here 0) - .var (.entry (.next .here)))

private def spatialFactor (n : Nat) (p : TensorTy) : Expr (SliceVar n p) .int :=
  axisProduct (List.finRange p.shape.length)
    (fun a => .var (.inputAxis .here a.succ)) (fun a => .var (.outputAxis a))

private def sliceWeight (n : Nat) (p : TensorTy) : Expr (SliceVar n p) .int :=
  timeFactor n p * spatialFactor n p

private def sliceBody (n : Nat) (p : TensorTy) : Expr (SliceVar n p) p.kind :=
  .var (.entry (t := TimeTy n p) .here) * (sliceWeight n p).fromInteger p.kind

private def sliceEnv (w : Tensor (TimeTy n p)) (clock : Tensor TimeProbe)
    (out : Coord p.shape) (source : Coord (n :: p.shape)) (tick : Coord []) :
    {k : Kind} → SliceVar n p k → Scalar k
  | _, .outputAxis a => (out a).val
  | _, .inputAxis t a =>
    let positions : Tuple Position [TimeTy n p, TimeProbe] := .cons source (.cons tick .nil)
    ((positions.get t) a).val
  | _, .entry t =>
    let positions : Tuple Position [TimeTy n p, TimeProbe] := .cons source (.cons tick .nil)
    let values : Tuple Tensor [TimeTy n p, TimeProbe] := .cons w (.cons clock .nil)
    (values.get t) (positions.get t)

private theorem sliceWeight_eval (w : Tensor (TimeTy n p)) (i : Fin n)
    (out : Coord p.shape) (source : Coord (n :: p.shape)) (tick : Coord []) :
    (sliceWeight n p).eval (sliceEnv w (fun _ => i.val) out source tick) =
      if source = timeCoord i out then 1 else 0 := by
  classical
  let env := @sliceEnv _ _ w (fun _ => i.val) out source tick
  have ht : (timeFactor n p).eval env = if source 0 = i then 1 else 0 := by
    change (if ((source 0).val : ℤ) - i.val = 0 then 1 else 0) = _
    have he : ((source 0).val : ℤ) - i.val = 0 ↔ source 0 = i := by
      rw [sub_eq_zero]
      exact Int.ofNat_inj.trans Fin.ext_iff.symm
    simp only [he]
  have hs : (spatialFactor n p).eval env =
      if ∀ a : Fin p.shape.length, source a.succ = out a then 1 else 0 := by
    unfold spatialFactor
    rw [axisProduct_eval]
    simp only [List.mem_finRange, true_implies]
    change (if ∀ a : Fin p.shape.length, ((source a.succ).val : ℤ) = (out a).val
      then 1 else 0) = _
    simp [Fin.ext_iff]
  change ((timeFactor n p).eval env : ℤ) * (spatialFactor n p).eval env = _
  rw [ht, hs]
  simp only [eq_timeCoord_iff]
  split_ifs <;> simp_all

private noncomputable def scalarZero : (k : Kind) → Scalar k
  | .int => 0
  | .real => 0
  | .complex => 0

private theorem sliceBody_eval (w : Tensor (TimeTy n p)) (i : Fin n)
    (out : Coord p.shape) (source : Coord (n :: p.shape)) (tick : Coord []) :
    (sliceBody n p).eval (sliceEnv w (fun _ => i.val) out source tick) =
      if source = timeCoord i out then w source else scalarZero p.kind := by
  classical
  have hw := sliceWeight_eval w i out source tick
  cases p with
  | mk k s =>
    cases k <;>
      by_cases h : source = timeCoord i out <;>
      simp only [h, ite_true, ite_false] at hw ⊢ <;>
      simp [sliceBody, Expr.eval, Expr.fromInteger, hw, sliceEnv, Tuple.get, scalarZero]

/-- The slice selector is one contraction over the time-indexed tensor and clock. -/
private def sliceStep (w : Slot Γ (TimeTy n p)) (clock : Slot Γ TimeProbe) : Step Γ p :=
  .sum (.cons w (.cons clock .nil)) (sliceBody n p)

private theorem sliceStep_eval (env : Tuple Tensor Γ) (w : Slot Γ (TimeTy n p))
    (clock : Slot Γ TimeProbe) (i : Fin n) (hi : env.get clock = fun _ => (i.val : ℤ)) :
    (sliceStep w clock).eval env = timeSlice (env.get w) i := by
  classical
  funext out
  simp only [sliceStep, Step.eval, selectTensors]
  calc
    _ = ∑ source : Coord (n :: p.shape), ∑ tick : Coord [],
        (sliceBody n p).eval (@sliceEnv p n (env.get w) (env.get clock) out source tick) := by
      refine Finset.sum_congr rfl fun source _ => ?_
      refine Finset.sum_congr rfl fun tick _ => ?_
      change (sliceBody n p).eval _ = (sliceBody n p).eval _
      congr 1
      funext k v
      cases v <;> rfl
    _ = _ := by
      rw [hi]
      have hz (k : Kind) : scalarZero k = (0 : Scalar k) := by cases k <;> rfl
      simp only [Fintype.sum_unique, sliceBody_eval, hz, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, timeSlice]

private def allRefs : (ts : List TensorTy) → Tuple (Slot ts) ts
  | [] => .nil
  | _ :: ts => .cons .here (renameRefs (fun i => .next i) (allRefs ts))

private theorem select_allRefs (env : Tuple Tensor Γ) : selectTensors env (allRefs Γ) = env := by
  induction env with
  | nil => rfl
  | cons v rest ih =>
    change Tuple.cons v (selectTensors (.cons v rest) (renameRefs (fun i => .next i) (allRefs _))) = _
    rw [selected_rename _ rest (.cons v rest) (fun _ => rfl), ih]

private def sliceMap (n : Nat) (p : TensorTy) (ts : List TensorTy) :
    TensorMap (TimeTy n p :: TimeProbe :: ts) (p :: ts) :=
  .bind (sliceStep .here (.next .here))
    (.ret (.cons .here (renameRefs (fun t => .next (.next (.next t))) (allRefs ts))))

private theorem sliceMap_eval (w : Tensor (TimeTy n p)) (i : Fin n) (x : Tuple Tensor ts) :
    (sliceMap n p ts).eval (.cons w (.cons (fun _ => i.val) x)) = .cons (timeSlice w i) x := by
  simp only [sliceMap, TensorMap.eval, selectTensors, Tuple.get]
  rw [sliceStep_eval _ _ _ i rfl]
  rw [selected_rename (fun t => .next (.next (.next t))) x _ (fun _ => rfl), select_allRefs]
  rfl

private def indexLower (clock : Slot Γ TimeProbe) : Step Γ R0 :=
  ∑ᵀ over [clock as i] => (i + 1).toReal

private def indexUpper (n : Nat) (clock : Slot Γ TimeProbe) : Step Γ R0 :=
  ∑ᵀ over [clock as i] => (Expr.integer n - i).toReal

private def indexRegion (n : Nat) (p : TensorTy) (ts : List TensorTy) :
    Region (TimeTy n p) (TimeProbe :: ts) :=
  ⟨[[], []], .bind (indexLower (.next .here))
    (.bind (indexUpper n (.next (.next .here)))
      (.ret (.cons (.next .here) (.cons .here .nil))))⟩

private theorem indexRegion_mem (w : Tensor (TimeTy n p)) (j : ℤ) (x : Tuple Tensor ts) :
    (indexRegion n p ts).Mem w (.cons (fun _ => j) x) ↔ 0 ≤ j ∧ j < n := by
  change ((∀ _ : Coord [], 0 < ∑ _ : Coord [], ((j + 1 : ℤ) : ℝ)) ∧
    (∀ _ : Coord [], 0 < ∑ _ : Coord [], (((n : ℤ) - j : ℤ) : ℝ)) ∧ True) ↔ _
  simp only [Fintype.sum_unique, forall_const, Int.cast_pos, and_true, sub_pos]
  omega

private def sliceRegion (n : Nat) (r : Region p ts) :
    Region (TimeTy n p) (TimeProbe :: ts) :=
  ⟨r.shapes, pipeMaps (sliceMap n p ts) r.residuals⟩

private theorem sliceRegion_mem (r : Region p ts) (w : Tensor (TimeTy n p))
    (i : Fin n) (x : Tuple Tensor ts) :
    (sliceRegion n r).Mem w (.cons (fun _ => i.val) x) ↔ r.Mem (timeSlice w i) x := by
  unfold Region.Mem sliceRegion
  rw [pipeMaps_eval, sliceMap_eval]

/-- Certify every time slice using a single local certificate. The premise guards
the time selector so it only tests valid slices. -/
def atEveryTime (n : Nat) (c : Certificate p ts) : Certificate (TimeTy n p) (TimeProbe :: ts) where
  premise := (indexRegion n p ts).inter (sliceRegion n c.premise)
  conclusion := sliceRegion n c.conclusion

theorem atEveryTime_holds_iff (n : Nat) (c : Certificate p ts) (w : Tensor (TimeTy n p)) :
    (∀ x, (atEveryTime n c).premise.Mem w x → (atEveryTime n c).conclusion.Mem w x) ↔
      ∀ (i : Fin n) x, c.premise.Mem (timeSlice w i) x → c.conclusion.Mem (timeSlice w i) x := by
  constructor
  · intro h i x hp
    have hi : 0 ≤ (i.val : ℤ) ∧ (i.val : ℤ) < n := by exact_mod_cast
      (show 0 ≤ i.val ∧ i.val < n from ⟨Nat.zero_le _, i.isLt⟩)
    exact (sliceRegion_mem c.conclusion w i x).mp (h (.cons (fun _ => i.val) x)
      ((Region.inter_mem _ _ _ _).mpr ⟨(indexRegion_mem w _ x).mpr hi, (sliceRegion_mem c.premise w i x).mpr hp⟩))
  · intro h allTests
    cases allTests with
    | cons clock x =>
      let j := clock (default : Coord [])
      have hj : clock = fun _ => j := funext (fun z => congrArg clock (Subsingleton.elim z _))
      rw [hj]
      intro hp
      obtain ⟨hi, hlocal⟩ := (Region.inter_mem (indexRegion n p ts) (sliceRegion n c.premise) w _).mp hp
      obtain ⟨nonneg, bound⟩ := (indexRegion_mem w j x).mp hi
      let i : Fin n := ⟨j.toNat, by omega⟩
      have he : (i.val : ℤ) = j := Int.toNat_of_nonneg nonneg
      rw [← he] at hlocal ⊢
      exact (sliceRegion_mem c.conclusion w i x).mpr
        (h i x ((sliceRegion_mem c.premise w i x).mp hlocal))

/-- A shared-witness obligation projecting a complete time-indexed tensor. -/
def batchObligation (n : Nat) (c : Certificate p ts)
    (witnessMap : TensorMap [P] [TimeTy n p]) : Obligation P where
  parameter := TimeTy n p
  inputs := TimeProbe :: ts
  claim := atEveryTime n c
  witnessMap := witnessMap

theorem batchObligation_holds_iff (n : Nat) (c : Certificate p ts)
    (witnessMap : TensorMap [P] [TimeTy n p]) (w : Tensor P) :
    (batchObligation n c witnessMap).HoldsAt w ↔
      ∀ (i : Fin n) x,
        c.premise.Mem (timeSlice ((batchObligation n c witnessMap).witness w) i) x →
        c.conclusion.Mem (timeSlice ((batchObligation n c witnessMap).witness w) i) x :=
  atEveryTime_holds_iff n c _

end NumericalCertificates.Auxiliary
