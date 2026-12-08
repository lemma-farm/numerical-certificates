import Translation.TreeCandidateGather
import Translation.TreeCandidateStaticCompiler
import Translation.TreeCandidateGaugeProgram

namespace AlpogeBuckmaster.Translation.TreeRowNative
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell CellCalculus Assembly
open CellCalculusRecord (FiniteLayout NativeVar)
open TreeCandidate.Program
open TreeGauge (EntriesVanish)
open private gatherKernel gatherKernel_read from Translation.TreeCandidateGather
open private zeroCheck zeroCheck_pass guard from Translation.TreeCandidateGaugeProgram
noncomputable section

variable {n k : ℕ} {Q P : TensorTy} {shift : RowShift.Layout n}
  {l : FiniteLayout Q shift k} {p : TreeCandidate.Static.Plan l}

private def gatherViews {rows cols r c : ℕ} (tree : Values P p.Data) (m : Values P (CMat rows cols))
    (row : Fin r → Fin rows) (col : Fin c → Fin cols) : Values P (CMat r c) :=
  (collect (.cons m (.cons (tree.pipeMaps (TreeCandidate.Packed.intVector fun i => (row i).val))
    (.cons (tree.pipeMaps (TreeCandidate.Packed.intVector fun i => (col i).val)) .nil)))).pipeMaps
      (gatherKernel rows cols r c)

private theorem gatherViews_at {rows cols r c : ℕ} (tree : Values P p.Data) (m : Values P (CMat rows cols))
    (row : Fin r → Fin rows) (col : Fin c → Fin cols) (v : Tensor P) (i : Fin r) (j : Fin c) :
    read (gatherViews tree m row col) v (pairCoord i j) =
      read m v (pairCoord (row i) (col j)) := by
  unfold gatherViews TreeCandidate.Program.read
  rw [TensorMap.pipeMaps_eval]
  simp only [collect_cons_eval, collect_nil_eval]
  have index (count : ℕ) (f : Fin count → ℤ) :
      read (tree.pipeMaps (TreeCandidate.Packed.intVector f)) v = fun o => f (o 0) := by
    rw [read_pipeMaps]
    exact TreeCandidate.Packed.intVector_read _ _
  rw [index, index]
  exact gatherKernel_read _ row col i j

def noCredit (l : FiniteLayout Q shift k) (K : Fin n) (a : NativeVar shift K) : Bool :=
  decide (∀ j : Fin l.patchCount, ∀ d : Fin (l.patch j).dataCount,
    l.embeddingRow ⟨l.creditOwner j d,.inl (.inl (l.creditCoord j d))⟩ ≠
    l.embeddingRow ⟨K,.inl (.inl a)⟩)

/-- The unused coordinate vanishes on both sides of the exact packed cell form. -/
def unusedRegions (p : TreeCandidate.Static.Plan l) (cell : Values P Q) (tree : Values P p.Data)
    (K : Fin n) (a : NativeVar shift K) : List (Region P (Tests p.width)) :=
  let form := cell.pipeMaps (l.cellForm K)
  let i := l.cellRow K (.inl (.inl a))
  [zeroCheck (gatherViews tree form (fun _ : Fin 1 => i) id),
   zeroCheck (gatherViews tree form id (fun _ : Fin 1 => i)),
   guard (noCredit l K a)]

theorem unusedForms_of_mem (p : TreeCandidate.Static.Plan l) (cell : Values P Q) (tree : Values P p.Data)
    (K : Fin n) (a : NativeVar shift K) (v : Tensor P)
    (pass : ∀ r ∈ unusedRegions p cell tree K a, ∀ ε > 0, r.Mem v (tests (fun _ => 0) ε)) :
    ∀ j, read (cell.pipeMaps (l.cellForm K)) v (pairCoord (l.cellRow K (.inl (.inl a))) j) = 0 ∧
      read (cell.pipeMaps (l.cellForm K)) v (pairCoord j (l.cellRow K (.inl (.inl a)))) = 0 := by
  intro j
  let form := cell.pipeMaps (l.cellForm K)
  let i := l.cellRow K (.inl (.inl a))
  have row := (zeroCheck_pass (gatherViews tree form (fun _ : Fin 1 => i) id) v
    (fun ε he => pass _ (by simp [unusedRegions, form, i]) ε he)).at (0 : Fin 1) j
  have col := (zeroCheck_pass (gatherViews tree form id (fun _ : Fin 1 => i)) v
    (fun ε he => pass _ (by simp [unusedRegions, form, i]) ε he)).at j (0 : Fin 1)
  simp only [gatherViews_at, id_eq] at row col
  exact ⟨row,col⟩

theorem unusedCredit_of_mem (p : TreeCandidate.Static.Plan l) (cell : Values P Q) (tree : Values P p.Data)
    (K : Fin n) (a : NativeVar shift K) (v : Tensor P)
    (pass : ∀ r ∈ unusedRegions p cell tree K a, ∀ ε > 0, r.Mem v (tests (fun _ => 0) ε)) :
    noCredit l K a = true := by
  have h := pass (guard (noCredit l K a)) (by simp [unusedRegions]) 1 zero_lt_one
  generalize eq : noCredit l K a = b at h ⊢
  cases b
  · change (∀ _ : Coord [], (0 : ℝ) < 0) ∧ True at h
    exact (lt_irrefl (0 : ℝ) (h.1 (fun i => i.elim0))).elim
  · rfl

end
end AlpogeBuckmaster.Translation.TreeRowNative
