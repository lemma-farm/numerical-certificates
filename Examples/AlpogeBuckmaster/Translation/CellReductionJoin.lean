import Certificate.CellReductionJoin
import Translation.AppendBlock
import Translation.JetSelectedIndex

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates RealNode
open private dataMap from Certificate.AppendBlock
open private one select_all select_lift from Translation.AppendBlock
open private countBad addCounts badCount dispatch firstSlot lastSlot realTensors selectRegion
  from Certificate.CellReductionJoin
open private inputRefs liftRefs from NumericalCertificates.DSL
open private sumPositions lookup from NumericalCertificates.Real
open private TensorMap.selected_rename from NumericalCertificates.Auxiliary
open TensorMap (pipeMaps_eval pairMaps_eval)
noncomputable section

def read (v : TensorMap [P] [A]) (w : Tensor P) : Tensor A := (v.eval (.cons w .nil)).get .here

private theorem first_get (xs : Tuple Tensor T) (ys : Tuple Tensor U) (i : Slot T t) :
    (xs.append ys).get (firstSlot U i) = xs.get i := by
  induction i with
  | here => cases xs; rfl
  | next j ih => cases xs with | cons x xs => exact ih xs

private theorem last_get (xs : Tuple Tensor T) (ys : Tuple Tensor U) (i : Slot U t) :
    (xs.append ys).get (lastSlot T i) = ys.get i := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => exact ih

private theorem firstArgs_eval (v : TensorMap [P] [A]) (w : Tensor P) (tag : Tensor Tag)
    (xs : Tuple Tensor T) (ys : Tuple Tensor U) :
    (firstArgs T U v).eval (.cons w (.cons tag (xs.append ys))) = .cons (read v w) xs := by
  simp only [firstArgs, dataMap, pairMaps_eval, pipeMaps_eval]
  let env := Tuple.cons w (.cons tag (xs.append ys))
  let r : TensorMap.Ren T (P :: JointTests T U) := fun i => .next (.next (firstSlot U i))
  change (v.eval (.cons w .nil)).append (selectTensors env (TensorMap.renameRefs r (inputRefs T))) = _
  rw [TensorMap.selected_rename r xs env (fun i => first_get xs ys i), select_all, one (v.eval _)]
  rfl

private theorem lastArgs_eval (v : TensorMap [P] [A]) (w : Tensor P) (tag : Tensor Tag)
    (xs : Tuple Tensor T) (ys : Tuple Tensor U) :
    (lastArgs T U v).eval (.cons w (.cons tag (xs.append ys))) = .cons (read v w) ys := by
  simp only [lastArgs, dataMap, pairMaps_eval, pipeMaps_eval]
  let env := Tuple.cons w (.cons tag (xs.append ys))
  let r : TensorMap.Ren U (P :: JointTests T U) := fun i => .next (.next (lastSlot T i))
  change (v.eval (.cons w .nil)).append (selectTensors env (TensorMap.renameRefs r (inputRefs U))) = _
  rw [TensorMap.selected_rename r ys env (fun i => last_get xs ys i), select_all, one (v.eval _)]
  rfl

private def zeroCoord : Coord [] := fun i => i.elim0

private theorem sum_scalar (f : Coord [] → ℝ) : (∑ o, f o) = f zeroCoord := by
  apply Finset.sum_eq_single zeroCoord _ (by simp)
  intro i _ h
  exact (h (funext fun j => j.elim0)).elim

private def bad (x : ℝ) : ℝ := if x ≤ 0 then 1 else 0

private theorem countBad_eval (x : Tensor ⟨.real,s⟩) (env : Tuple Tensor Γ)
    (i : Slot Γ ⟨.real,s⟩) (h : env.get i = x) (o : Coord []) :
    (countBad s i).eval env o = ∑ j : Coord s, bad (x j) := by
  unfold countBad
  simp only [Step.eval, sumPositions, selectTensors, JetSpline.nonnegativeSide_eval, Expr.eval, lookup,
    Tuple.get, h, bad, neg_nonneg]

private theorem addCounts_eval (a b : Tensor R0) (o : Coord []) :
    (addCounts.eval (.cons a (.cons b .nil))).get .here o = a zeroCoord + b zeroCoord := by
  change (∑ i : Coord [], ∑ j : Coord [], (a i + b j)) = _
  simp only [sum_scalar]

private def badRead (ss : List Shape) (x : Tuple Tensor (realTensors ss)) : ℝ :=
  ((badCount ss).eval x).get .here zeroCoord

private theorem badRead_cons (u : Tensor ⟨.real,s⟩) (v : Tuple Tensor (realTensors ss)) :
    badRead (s :: ss) (.cons u v) = (∑ i : Coord s, bad (u i)) + badRead ss v := by
  unfold badRead
  simp only [badCount, pipeMaps_eval, pairMaps_eval]
  change (addCounts.eval ((Tuple.cons ((countBad s .here).eval (.cons u v)) .nil).append
    ((badCount ss).eval (selectTensors (.cons u v) (liftRefs _ (inputRefs _)))))).get .here zeroCoord = _
  have tail : selectTensors (.cons u v) (liftRefs _ (inputRefs _)) = v := by
    rw [select_lift, select_all]
  rw [tail, one ((badCount ss).eval v)]
  change (addCounts.eval (.cons ((countBad s .here).eval (.cons u v))
    (.cons (((badCount ss).eval v).get .here) .nil))).get .here zeroCoord = _
  rw [addCounts_eval, countBad_eval _ _ _ rfl]
  rfl

private theorem bad_nonnegative (a : ℝ) : 0 ≤ bad a := by
  unfold bad
  split <;> norm_num

private theorem bad_eq_zero_iff (a : ℝ) : bad a = 0 ↔ 0 < a := by
  unfold bad
  by_cases h : a ≤ 0
  · simp [h, h.not_gt]
  · simp [h, lt_of_not_ge h]

private theorem badRead_spec (ss : List Shape) (x : Tuple Tensor (realTensors ss)) :
    0 ≤ badRead ss x ∧ (badRead ss x = 0 ↔ allPositive ss x) := by
  induction ss with
  | nil => cases x; simp [badRead, badCount, TensorMap.eval, Step.eval, sumPositions, Expr.eval, allPositive,
      selectTensors, Tuple.get]
  | cons s ss ih =>
    cases x with | cons u v =>
      rw [badRead_cons]
      have head : 0 ≤ ∑ i : Coord s, bad (u i) := Finset.sum_nonneg (fun i _ => bad_nonnegative (u i))
      obtain ⟨tail, same⟩ := ih v
      refine ⟨add_nonneg head tail, ?_⟩
      rw [add_eq_zero_iff_of_nonneg head tail, same]
      simp only [allPositive, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => bad_nonnegative (u i)),
        Finset.mem_univ, true_implies, bad_eq_zero_iff]

private theorem dispatch_eval (tag : ℤ) (a b : Tensor R0) (o : Coord []) :
    (dispatch.eval (.cons (fun _ => tag) (.cons a (.cons b .nil)))).get .here o =
      let n := if tag = 0 then a zeroCoord else b zeroCoord
      1 - n/n := by
  let gate : ℝ := ((if tag = 0 then 1 else 0 : ℤ) : ℝ)
  let n := ∑ _ : Coord [], ∑ i : Coord [], ∑ j : Coord [], (gate * a i + (1-gate) * b j)
  change (∑ _ : Coord [], (1 - n/n)) = _
  simp only [sum_scalar, n]
  by_cases h : tag = 0 <;> simp [gate, h]

private theorem normalized_pos (x : ℝ) : 0 < 1 - x/x ↔ x = 0 := by
  by_cases h : x = 0 <;> simp [h]

private theorem selectRegion_mem (v1 : TensorMap [P] [A]) (v2 : TensorMap [P] [B])
    (a : Region A T) (b : Region B U) (w : Tensor P) (t : ℤ) (xs : Tuple Tensor T) (ys : Tuple Tensor U) :
    (selectRegion v1 v2 a b).Mem w (.cons (fun _ => t) (xs.append ys)) ↔
      if t = 0 then a.Mem (read v1 w) xs else b.Mem (read v2 w) ys := by
  simp only [selectRegion, Region.Mem, pipeMaps_eval, pairMaps_eval, firstArgs_eval, lastArgs_eval]
  let a' := a.residuals.eval (.cons (read v1 w) xs)
  let b' := b.residuals.eval (.cons (read v2 w) ys)
  let l := (badCount a.shapes).eval a'
  let r := (badCount b.shapes).eval b'
  change allPositive [[]] (dispatch.eval (.cons (fun _ => t) (l.append r))) ↔ _
  rw [one l, one r]
  let out := dispatch.eval (.cons (fun _ => t) (.cons (l.get .here) (.cons (r.get .here) .nil)))
  change allPositive [[]] out ↔ _
  rw [one out]
  change ((∀ o : Coord [], 0 < out.get .here o) ∧ True) ↔ _
  simp only [and_true, out, dispatch_eval, normalized_pos]
  by_cases h : t = 0
  · simp only [h, ite_true]
    exact ⟨fun h => (badRead_spec a.shapes a').2.mp (h zeroCoord),
      fun h _ => (badRead_spec a.shapes a').2.mpr h⟩
  · simp only [h, ite_false]
    exact ⟨fun h => (badRead_spec b.shapes b').2.mp (h zeroCoord),
      fun h _ => (badRead_spec b.shapes b').2.mpr h⟩

private def zeros : (xs : List TensorTy) → Tuple Tensor xs
  | [] => .nil
  | t :: xs => .cons (fun _ => match t.kind with | .int => 0 | .real => 0 | .complex => 0) (zeros xs)

/-- Recover the original certificate even if the other branch has an empty premise. -/
def firstWitness (v1 : TensorMap [P] [A]) (v2 : TensorMap [P] [B])
    (a : Certificate A T) (b : Certificate B U) (w : (join v1 v2 a b).witness) : a.witness :=
  ⟨read v1 w.val, fun xs h => by
    have pre := selectRegion_mem v1 v2 a.premise b.premise w.val 0 xs (zeros U)
    have post := selectRegion_mem v1 v2 a.conclusion b.conclusion w.val 0 xs (zeros U)
    simp only [ite_true] at pre post
    exact post.mp (w.property _ (pre.mpr h))⟩

/-- Recover the original certificate even if the first branch has an empty premise. -/
def lastWitness (v1 : TensorMap [P] [A]) (v2 : TensorMap [P] [B])
    (a : Certificate A T) (b : Certificate B U) (w : (join v1 v2 a b).witness) : b.witness :=
  ⟨read v2 w.val, fun ys h => by
    have pre := selectRegion_mem v1 v2 a.premise b.premise w.val 1 (zeros T) ys
    have post := selectRegion_mem v1 v2 a.conclusion b.conclusion w.val 1 (zeros T) ys
    simp only [one_ne_zero, ite_false] at pre post
    exact post.mp (w.property _ (pre.mpr h))⟩

theorem exists_of_valid (v1 : TensorMap [P] [A]) (v2 : TensorMap [P] [B])
    (a : Certificate A T) (b : Certificate B U) (h : (join v1 v2 a b).Valid) :
    ∃ w : Tensor P, IncludedAt (read v1 w) a.premise a.conclusion ∧
      IncludedAt (read v2 w) b.premise b.conclusion := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, (firstWitness v1 v2 a b ⟨w,hw⟩).property, (lastWitness v1 v2 a b ⟨w,hw⟩).property⟩

end
end AlpogeBuckmaster.Translation.CellReduction
