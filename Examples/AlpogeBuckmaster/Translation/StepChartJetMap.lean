import Certificate.MovedSlopeJet
import Translation.StepProfileJet
import Translation.JetSelectedIndex

namespace AlpogeBuckmaster.Translation.StepPhase
open NumericalCertificates RealNode Breakdown.CellReduction.Instantiation
open Breakdown.CellCert.GivenFields (cellIndex)
open private jet_eval gate gate_fin from Auxiliary.StepJoins
open private selectedJet chartJetOrder from Certificate.MovedSlopeJet
noncomputable section

private theorem selectedJet_eval (c : Slot Γ (Mat (n+2) (d+1))) (k : Slot Γ (Vec (n+3)))
    (t : Slot Γ R0) (env : Tuple Tensor Γ) (o : ℕ) (ho : o ≤ 2) (z : ℝ)
    (ht : env.get t = fun _ => z) (u : Coord []) :
    (selectedJet c k t o).eval env u =
      ∑ i : Fin (n+2), ∑ p : Fin (d+1),
        if env.get k (vecCoord i.castSucc) ≤ z ∧ z < env.get k (vecCoord i.succ) then
          env.get c (pairCoord i p)*jetValue o p.val z else 0 := by
  let mark (a b : ℝ) := if a ≤ z ∧ z < b then (1 : ℝ) else 0
  let term (v : Coord [n+2,d+1]) (j h : Coord [n+3]) :=
    gate (j 0).val (v 0).val * gate (h 0).val ((v 0).val+1) *
      mark (env.get k j) (env.get k h) * env.get c v * jetValue o (v 1).val z
  trans ∑ v : Coord [n+2,d+1], ∑ j : Coord [n+3], ∑ h : Coord [n+3], ∑ _ : Coord [], term v j h
  · change (∑ v : Coord [n+2,d+1], ∑ j : Coord [n+3], ∑ h : Coord [n+3], ∑ e : Coord [], _) = _
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun e _ => ?_
    change gate (j 0).val (v 0).val * gate (h 0).val ((v 0).val+1) *
      ((JetSpline.nonnegativeSide _).eval _) *
      (1-(JetSpline.nonnegativeSide _).eval _) * env.get c v * ((jet o _ _).eval _) = _
    rw [JetSpline.nonnegativeSide_eval, JetSpline.nonnegativeSide_eval,jet_eval _ _ _ (v 1).val o rfl ho]
    change gate (j 0).val (v 0).val * gate (h 0).val ((v 0).val+1) *
      (if 0 ≤ env.get t e - env.get k j then 1 else 0) *
      (1-(if 0 ≤ env.get t e - env.get k h then 1 else 0)) *
      env.get c v * jetValue o (v 1).val (env.get t e) = term v j h
    rw [congrFun ht e]
    simp only [term,mark,sub_nonneg]
    by_cases a : env.get k j ≤ z <;> by_cases b : env.get k h ≤ z <;>
      simp [a,b,lt_iff_not_ge]
  · have single (a : ℝ) : (∑ _ : Coord [], a) = a := by simp [Coord]
    simp only [single]
    simp_rw [sumMatrix,sumVector]
    change (∑ i : Fin (n+2), ∑ p : Fin (d+1), ∑ j : Fin (n+3), ∑ h : Fin (n+3),
      gate j.val i.castSucc.val * gate h.val ((i.val : ℤ)+1) *
        mark (env.get k (vecCoord j)) (env.get k (vecCoord h)) *
        env.get c (pairCoord i p) * jetValue o p.val z) = _
    have cast (i : Fin (n+2)) : (i.val : ℤ)+1 = i.succ.val := by
      change (i.val : ℤ)+1 = ((i.val+1 : ℕ) : ℤ)
      omega
    simp_rw [cast,gate_fin]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single i.castSucc]
    · simp only [ite_true, one_mul]
      rw [Finset.sum_eq_single i.succ]
      · by_cases inside : env.get k (vecCoord i.castSucc) ≤ z ∧ z < env.get k (vecCoord i.succ) <;>
          simp [mark,inside]
      · intro h _ ne
        simp [ne]
      · simp
    · intro j _ ne
      simp [ne]
    · simp

private theorem selected_bounds (w : (certificate n d).witness) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    ∃ i : Fin (n+2), cellIndex (decode n d w.val).breaks t = i.val ∧
      ∀ j : Fin (n+2), (knotTable n d w.val (vecCoord j.castSucc) ≤ t ∧
        t < knotTable n d w.val (vecCoord j.succ)) ↔ j=i := by
  let k (i : Fin (n+3)) := knotTable n d w.val (vecCoord i)
  obtain ⟨_, h0, h1, mono⟩ := knot_geometry w
  obtain ⟨i, hi, lo, hi'⟩ := JetSpline.selected_index k mono t
  have low : k i.castSucc ≤ t := by
    rcases lo with e|h
    · rw [show i.castSucc = 0 from Fin.ext e, show k 0 = 0 from h0]
      exact ht
    · exact h
  have high : t < k i.succ := by
    rcases hi' with e|h
    · rw [show i.succ = Fin.last (n+2) from Fin.ext (by simp [e]),
        show k (Fin.last (n+2)) = 1 from h1]
      exact ht1
    · exact h
  refine ⟨i,hi,fun j => ⟨?_,fun e => e.symm ▸ ⟨low,high⟩⟩⟩
  rintro ⟨l,h⟩
  by_contra ne
  rcases lt_or_gt_of_ne ne with e|e
  · have comp : j.succ ≤ i.castSucc := Fin.le_iff_val_le_val.mpr
      (Nat.succ_le_of_lt (Fin.lt_def.mp e))
    exact h.not_ge ((mono.monotone comp).trans low)
  · have comp : i.succ ≤ j.castSucc := Fin.le_iff_val_le_val.mpr
      (Nat.succ_le_of_lt (Fin.lt_def.mp e))
    exact high.not_ge ((mono.monotone comp).trans l)

theorem chartJetMap_eval (w : (certificate n d).witness) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    (chartJetMap n d).eval (.cons w.val (.cons (fun _ => t) .nil)) =
      .cons (fun _ => chartJet (decode n d w.val) 0 t)
        (.cons (fun _ => chartJet (decode n d w.val) 1 t)
          (.cons (fun _ => chartJet (decode n d w.val) 2 t) .nil)) := by
  let c := coefficients n d w.val
  let k := knotTable n d w.val
  let env : Tuple Tensor [Mat (n+2) (d+1),Vec (n+3),Data n d,R0] :=
    .cons c (.cons k (.cons w.val (.cons (fun _ => t) .nil)))
  obtain ⟨i,idx,hs⟩ := selected_bounds w ht ht1
  let args : Tuple Tensor [Data n d,R0] := .cons w.val (.cons (fun _ => t) .nil)
  have eval (o : ℕ) (ho : o ≤ 2) :
      (chartJetOrder n d o).eval args =
        .cons (fun _ => chartJet (decode n d w.val) o t) .nil := by
    let f := (selectedJet (.here : Slot [Mat (n+2) (d+1),Vec (n+3),Data n d,R0] _)
      (.next .here) (.next (.next (.next .here))) o).eval env
    change Tuple.cons f .nil = _
    suffices eq : f = fun _ => chartJet (decode n d w.val) o t by rw [eq]
    funext u
    dsimp only [f]
    rw [selectedJet_eval _ _ _ _ _ ho t rfl,chartJet,idx,piece_derivative]
    change (∑ j : Fin (n+2), ∑ p : Fin (d+1),
      if k (vecCoord j.castSucc) ≤ t ∧ t < k (vecCoord j.succ) then
        c (pairCoord j p)*jetValue o p.val t else 0) = _
    rw [Finset.sum_eq_single i]
    · have inside : k (vecCoord i.castSucc) ≤ t ∧ t < k (vecCoord i.succ) := (hs i).2 rfl
      simp [inside,c]
    · intro j _ hj
      have outside : ¬(k (vecCoord j.castSucc) ≤ t ∧ t < k (vecCoord j.succ)) :=
        fun h => hj ((hs j).1 h)
      simp [outside]
    · simp
  change (chartJetMap n d).eval args = _
  rw [chartJetMap,TensorMap.pairMaps_eval,TensorMap.pairMaps_eval,
    eval 0 (by decide),eval 1 (by decide),eval 2 (by decide)]
  rfl

end
end AlpogeBuckmaster.Translation.StepPhase
