import Translation.PairSurrogatePackedLayout
import Translation.PairSurrogateNativeNumeric

namespace AlpogeBuckmaster.Translation.PairSurrogate.Native

open NumericalCertificates RealNode AssemblyGamma CellCalculusRecord
noncomputable section

variable {P : TensorTy} {s : RowShift.Layout n} {l : FiniteLayout P s k}

theorem PackedLayout.mem_cell (a : PackedLayout l) (m : ℕ) (K : Fin n) (r : Region P Tests)
    (hr : r ∈ a.cellTests m K) : r ∈ a.tests m := by
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨K,List.mem_finRange K,hr⟩))

theorem PackedLayout.row_mem (a : PackedLayout l) (m : ℕ) (K : Fin n) (i : Fin k) (ι : l.pairLabels) :
    a.rowCheck m K i ι ∈ a.tests m := by
  apply a.mem_cell m K
  have member : a.rowCheck m K i ι ∈
      ((List.finRange k).flatMap fun i => l.pairLabels.attach.toList.map (a.rowCheck m K i)) :=
    List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
      List.mem_map.mpr ⟨ι, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩⟩
  simp [PackedLayout.cellTests, member]

theorem PackedLayout.radius_pos (a : PackedLayout l) {m : ℕ} (w : (a.certificate m).witness) (K : Fin n) :
    0 < scalar (a.radius K) w.val := by
  apply positive_of_projection (a.tests m) w
  apply a.mem_cell m K
  simp [PackedLayout.cellTests]

theorem PackedLayout.cellCap (a : PackedLayout l) {m : ℕ} (w : (a.certificate m).witness) (K : Fin n) :
    scalar (a.cost K) w.val ≤ scalar (a.cap K) w.val := by
  apply weak_of_projection (a.tests m) w
  apply a.mem_cell m K
  simp [PackedLayout.cellTests]

theorem PackedLayout.globalCap (a : PackedLayout l) {m : ℕ} (w : (a.certificate m).witness) :
    scalar a.totalCost w.val ≤ scalar a.global w.val :=
  weak_of_projection (a.tests m) w a.global a.totalCost (by simp [PackedLayout.tests])

theorem PackedLayout.slack_checks (a : PackedLayout l) {m : ℕ} (w : (a.certificate m).witness) :
    (l.pairSlack w.val).Checks := by
  intro K
  apply (EntryChargeData.pairSlackChecks_iff _ _).mpr
  constructor
  · intro o
    let j : Fin (l.slackCount K) := o 0
    have member : positiveScalar (a.weight K j) ∈
        ((List.finRange (l.slackCount K)).map fun j => positiveScalar (a.weight K j)) :=
      List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩
    have valid : positiveScalar (a.weight K j) ∈ a.tests m := by
      apply a.mem_cell m K
      simp [PackedLayout.cellTests, member]
    have h := positive_of_projection (a.tests m) w _ valid
    rw [PackedLayout.weight, scalar_vector_entry] at h
    have same : vecCoord j = o := by
      funext i
      exact Fin.cases rfl (fun t => Fin.elim0 t) i
    exact same ▸ h
  · have valid : weakMargin (a.localKappa K) zeroScalar ∈ a.tests m := by
      apply a.mem_cell m K
      simp [PackedLayout.cellTests]
    have h := weak_of_projection (a.tests m) w _ _ valid
    rw [scalar_zero, PackedLayout.localKappa, scalar_vector_entry] at h
    exact h

end
end AlpogeBuckmaster.Translation.PairSurrogate.Native
