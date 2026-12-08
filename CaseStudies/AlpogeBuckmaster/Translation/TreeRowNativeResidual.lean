import Certificate.TreeRowNativeResidual
import Translation.TreeCandidateGather
import Translation.TreeCandidateStaticCompiler
import Auxiliary.TreeRowReasonSplit

namespace AlpogeBuckmaster.Translation.TreeRowNative
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell Assembly
open TreeCandidate.Program
open private gateR gateR_eq gateC gateC_eq from Auxiliary.TreeGaugeKernel
open private intGate intGate_eq from Auxiliary.TreeRowReasonSplit
open private pair_eta from Translation.TreeCandidate
noncomputable section

private theorem rowResidual_at (a b : Tensor (CMat 1 slaved)) (ε : ℝ) (j : Fin slaved) :
    ((rowResidual slaved).eval (.cons a (.cons b (.cons (fun _ => ε) .nil)))).get .here
      (pairCoord (0 : Fin 1) j) =
    ε - Complex.normSq (a (pairCoord (0 : Fin 1) j) - b (pairCoord (0 : Fin 1) j)) := by
  change (∑ u : Coord [1,slaved], ∑ v : Coord [1,slaved], ∑ _ : Coord [],
    (ε - Complex.normSq (a u - b v)) * gateR (0 : Fin 1) (u 0) * gateR j (u 1) *
      gateR (0 : Fin 1) (v 0) * gateR j (v 1)) = _
  simp_rw [sumMatrix]
  change (∑ i : Fin 1, ∑ k : Fin slaved, ∑ t : Fin 1, ∑ s : Fin slaved, ∑ _ : Coord [],
    (ε - Complex.normSq (a (pairCoord i k) - b (pairCoord t s))) *
      gateR (0 : Fin 1) i * gateR j k * gateR (0 : Fin 1) t * gateR j s) = _
  simp [gateR_eq, mul_ite, Coord]

/-- Since the test slack can be arbitrarily small, the packed row comparison is exact. -/
theorem compareRow_at (a b : Values P (CMat 1 slaved)) (v : Tensor P)
    (pass : ∀ ε > 0, (compareRow (width := width) a b).Mem v (tests (fun _ => 0) ε))
    (j : Fin slaved) : read a v (pairCoord (0 : Fin 1) j) = read b v (pairCoord (0 : Fin 1) j) := by
  by_contra h
  let ε := Complex.normSq (read a v (pairCoord (0 : Fin 1) j) - read b v (pairCoord (0 : Fin 1) j))
  have hp : 0 < ε := Complex.normSq_pos.mpr (sub_ne_zero.mpr h)
  have checked := pass ε hp
  rw [compareRow, kernel_mem, TensorMap.pairMaps_eval, static_eval, TensorMap.pairMaps_eval,
    readTuple a v, readTuple b v, slack_eval] at checked
  have q : 0 < ((rowResidual slaved).eval (.cons (read a v) (.cons (read b v)
      (.cons (fun _ => ε) .nil)))).get .here (pairCoord (0 : Fin 1) j) :=
    checked.1 (pairCoord (0 : Fin 1) j)
  rw [rowResidual_at, sub_self] at q
  exact lt_irrefl _ q

private theorem partGate (p : Option (Fin slaved)) (j : Fin slaved) :
    intGate (j.val : ℤ) ((p.map fun i => (i.val : ℤ)).getD (-1)) =
      if p = some j then 1 else 0 := by
  cases p with
  | none =>
    have h : (j.val : ℤ) ≠ -1 := by omega
    simp [intGate_eq, h]
  | some i =>
    have h : (j.val : ℤ) = i.val ↔ i = j := by
      constructor
      · intro eq
        apply Fin.ext
        omega
      · rintro rfl
        rfl
    simp [intGate_eq, h]

theorem scaledPartRow_at (v : Tensor P) (conj : Bool) (re im : Option (Fin slaved))
    (scale : ℤ) (j : Fin slaved) :
    read (partRow P slaved conj re im scale) v (pairCoord (0 : Fin 1) j) =
      (scale : ℂ) * partVec re im conj j := by
  change ((scale : ℝ) : ℂ) *
    (⟨intGate j.val ((re.map fun i => (i.val : ℤ)).getD (-1)),
      ((if conj then -1 else 1 : ℤ) : ℝ) * intGate j.val ((im.map fun i => (i.val : ℤ)).getD (-1))⟩ : ℂ) = _
  push_cast
  rw [partGate, partGate]
  cases conj <;> by_cases hr : re = some j <;> by_cases hi : im = some j <;>
    simp [partVec, hr, hi, Complex.ext_iff]

theorem partRow_at (v : Tensor P) (conj : Bool) (re im : Option (Fin slaved)) (j : Fin slaved) :
    read (partRow P slaved conj re im) v (pairCoord (0 : Fin 1) j) = partVec re im conj j := by
  simpa only [Int.cast_one, one_mul] using scaledPartRow_at v conj re im 1 j

/-- Gather native row addresses and only the slaved columns from the signed-tree payload. -/
def packedRows {n k rows : ℕ} {Q : TensorTy} {shift : RowShift.Layout n}
    {l : CellCalculusRecord.FiniteLayout Q shift k} (p : TreeCandidate.Static.Plan l)
    (tree : Values P p.Data) (K : Fin n) (a : Fin rows → CellCalculusRecord.NativeVar shift K) :
    Values P (CMat rows p.slaved) :=
  tree.pipeMaps (TreeCandidate.Packed.gather
    (TreeCandidate.Packed.complexMatrix (rows := l.embeddingCount) (cols := p.width)
      (TreeCandidate.Packed.fieldOffset 0 p.compiler.sharedFields 0))
    (fun i => l.embeddingRow ⟨K,.inl (.inl (a i))⟩)
    (fun j => finSumFinEquiv (.inl j)))

theorem packedRows_at {n k rows : ℕ} {Q : TensorTy} {shift : RowShift.Layout n}
    {l : CellCalculusRecord.FiniteLayout Q shift k} (p : TreeCandidate.Static.Plan l)
    (tree : Values P p.Data) (v : Tensor P) (K : Fin n)
    (a : Fin rows → CellCalculusRecord.NativeVar shift K) (i : Fin rows) (j : Fin p.slaved) :
    read (packedRows p tree K a) v (pairCoord i j) =
      read (TreeCandidate.Packed.complexMatrix (rows := l.embeddingCount) (cols := p.width)
        (TreeCandidate.Packed.fieldOffset 0 p.compiler.sharedFields 0)) (read tree v)
        (pairCoord (l.embeddingRow ⟨K,.inl (.inl (a i))⟩) (finSumFinEquiv (.inl j))) := by
  rw [packedRows, read_pipeMaps, TreeCandidate.Packed.gather_read]

abbrev packedRow {n k : ℕ} {Q : TensorTy} {shift : RowShift.Layout n}
    {l : CellCalculusRecord.FiniteLayout Q shift k} (p : TreeCandidate.Static.Plan l)
    (tree : Values P p.Data) (K : Fin n) (a : CellCalculusRecord.NativeVar shift K) :
    Values P (CMat 1 p.slaved) :=
  packedRows p tree K (fun _ => a)

theorem packedRow_at {n k : ℕ} {Q : TensorTy} {shift : RowShift.Layout n}
    {l : CellCalculusRecord.FiniteLayout Q shift k} (p : TreeCandidate.Static.Plan l)
    (tree : Values P p.Data) (v : Tensor P) (K : Fin n)
    (a : CellCalculusRecord.NativeVar shift K) (j : Fin p.slaved) :
    read (packedRow p tree K a) v (pairCoord (0 : Fin 1) j) =
      read (TreeCandidate.Packed.complexMatrix (rows := l.embeddingCount) (cols := p.width)
        (TreeCandidate.Packed.fieldOffset 0 p.compiler.sharedFields 0)) (read tree v)
        (pairCoord (l.embeddingRow ⟨K,.inl (.inl a)⟩) (finSumFinEquiv (.inl j))) :=
  packedRows_at p tree v K (fun _ => a) 0 j

theorem singletonRow_at (a : Values P (CMat 1 width)) (v : Tensor P) (j : Fin width) :
    read (a.pipeMaps (singletonRow width)) v (vecCoord j) =
      read a v (pairCoord (0 : Fin 1) j) := by
  rw [read_pipeMaps]
  change (∑ u : Coord [1,width], read a v u * gateC j (u 1)) = _
  rw [sumMatrix]
  change (∑ i : Fin 1, ∑ k : Fin width, read a v (pairCoord i k) * gateC j k) = _
  simp [gateC_eq, mul_ite]

/-- The vector view used by polynomial recurrences is the corresponding packed embedding row. -/
def packedVector {n k : ℕ} {Q : TensorTy} {shift : RowShift.Layout n}
    {l : CellCalculusRecord.FiniteLayout Q shift k} (p : TreeCandidate.Static.Plan l)
    (tree : Values P p.Data) (K : Fin n) (a : CellCalculusRecord.NativeVar shift K) :
    Values P (CVec p.slaved) :=
  (packedRow p tree K a).pipeMaps (singletonRow p.slaved)

theorem packedVector_at {n k : ℕ} {Q : TensorTy} {shift : RowShift.Layout n}
    {l : CellCalculusRecord.FiniteLayout Q shift k} (p : TreeCandidate.Static.Plan l)
    (tree : Values P p.Data) (v : Tensor P) (K : Fin n)
    (a : CellCalculusRecord.NativeVar shift K) (j : Fin p.slaved) :
    read (packedVector p tree K a) v (vecCoord j) =
      read (packedRow p tree K a) v (pairCoord (0 : Fin 1) j) :=
  singletonRow_at _ v j

theorem entriesVanish_zero (m n : ℕ) : TreeGauge.EntriesVanish (m := m) (n := n) (fun _ => 0) := by
  intro ε hε o
  let i : Fin m := o 0
  let j : Fin n := o 1
  rw [← pair_eta o]
  change (0 : ℝ) < ∑ u : Coord [m,n], ∑ _ : Coord [],
    (ε - Complex.normSq 0) * gateR i (u 0) * gateR j (u 1)
  rw [sumMatrix]
  change (0 : ℝ) < ∑ a : Fin m, ∑ b : Fin n, ∑ _ : Coord [],
    (ε - Complex.normSq 0) * gateR i a * gateR j b
  have gi (a : Fin m) : gateR i a = if i = a then 1 else 0 := gateR_eq i a
  have gj (b : Fin n) : gateR j b = if j = b then 1 else 0 := gateR_eq j b
  simp only [gi, gj]
  simpa [mul_ite, Coord] using hε

end
end AlpogeBuckmaster.Translation.TreeRowNative
