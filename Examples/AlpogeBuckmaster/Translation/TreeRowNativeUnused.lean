import Translation.TreeRowNativeChecks
import Translation.TreeRowNativeRead
import Translation.TreeCandidateStaticSources
import Translation.CellCalculusRecordCreditIndices
import Translation.TreeRowNativeUnusedForms

namespace AlpogeBuckmaster.Translation.TreeRowNative
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell CellCalculus Assembly
open CellCalculusRecord (FiniteLayout NativeVar)
open TreeCandidate.Program
open TreeGauge (EntriesVanish)
open private datumType_eq from Translation.TreeRowNative
open private CellRowPasses from Translation.TreeRowConditionsReasons
noncomputable section

variable {n k : ℕ} {Q P : TensorTy} {shift : RowShift.Layout n}
  {l : FiniteLayout Q shift k} {p : TreeCandidate.Static.Plan l}

set_option maxHeartbeats 500000 in
private theorem cellForm_paper (p : TreeCandidate.Static.Plan l) (cell : Values P Q) (tree : Values P p.Data)
    (v : Tensor P) (D : CellLayerData k C nE nM) (same : l.toLayout.mesh (read cell v) = D.mesh)
    (keys : p.KeyValues) (K : Fin D.mesh.count)
    (x y : CellVars (l.withCharges (read cell v) D same) (l.decodeWithPins (read cell v) D same) K) :
    read (cell.pipeMaps (l.cellForm (nativeCell l (read cell v) D same K))) v
      (pairCoord (l.paperRow (read cell v) D same K x) (l.paperRow (read cell v) D same K y)) =
      (l.decodeWithPins (read cell v) D same).cellForm K x y := by
  let w := read cell v
  let s := p.realize w D same keys
  let c := p.codes w D same keys
  let d := TreeCandidate.Packed.tables s c (read tree v)
  let a := p.realizedSources cell tree w D same keys
  have h := congrFun ((p.realizedSources_agreement cell tree v D same keys).cell K)
    (pairCoord (s.cellRow K x) (s.cellRow K y))
  exact h.trans ((TreeCandidate.leafTables_matches s d).cell K x y)

set_option maxHeartbeats 500000 in
private theorem credit_embedding_at (w : Tensor Q) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh) (j : Fin (l.decodeWithPins w D same).creditCount)
    (d : Fin ((l.decodeWithPins w D same).creditPatch j).dataCount) :
    ∃ (j' : Fin l.patchCount) (d' : Fin (l.patch j').dataCount),
      l.paperEmbedding w D same ⟨(l.decodeWithPins w D same).creditOwner j d,
        .inl (.inl ((l.decodeWithPins w D same).creditCoord j d))⟩ =
      l.embeddingRow ⟨l.creditOwner j' d',.inl (.inl (l.creditCoord j' d'))⟩ := by
  let R := l.decodeWithPins w D same
  let j' := TreeCandidate.Packed.creditIndex l w D same j
  let d' := d.cast (congrArg Bridge.CreditPatch.dataCount
    (TreeCandidate.Packed.creditPatchWithPins_at l w D same j))
  let K := R.creditOwner j d
  let K' := l.creditOwner j' d'
  let x := R.creditCoord j d
  let a := l.creditCoord j' d'
  have owner : nativeCell l w D same K = K' := CellCalculusRecord.decodeCreditOwner l w D same j d
  have b : HEq (datumEquiv l w D same K x) x := cast_heq (datumType_eq l w D same K) x
  have code : HEq x (cast (l.toLayout.cellVar_eq w K').symm a) :=
    CellCalculusRecord.decodeCreditCoord l w D same j d
  have address : (⟨nativeCell l w D same K, datumEquiv l w D same K x⟩ : Σ K, NativeVar shift K) =
      ⟨K',a⟩ :=
    Sigma.ext owner (b.trans (code.trans (cast_heq (l.toLayout.cellVar_eq w K').symm a)))
  exact ⟨j',d', (datum_embedding l w D same K x).trans
    (congrArg (fun a : Σ K, NativeVar shift K => l.embeddingRow ⟨a.1,.inl (.inl a.2)⟩) address)⟩

private theorem cellRowPasses_zero {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}
    {K : Fin D.mesh.count} (f : CellVars D R K → ℂ) (h : ∀ x, f x = 0) : CellRowPasses K f := by
  change TreeGauge.EntriesVanish (fun o : Coord [Fintype.card (CellVars D R K),1] =>
    f ((Fintype.equivFin (CellVars D R K)).symm (o 0)))
  simp only [h]
  exact entriesVanish_zero _ _

set_option maxHeartbeats 650000 in
/-- The tested unused row vanishes in the embedding and both sides of the cell form and owns no credit. -/
theorem unusedChecks_of_mem (z : Plan p) (cell : Values P Q) (tree : Values P p.Data)
    (v : (z.partCertificate tree).witness) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh (read cell v.val) = D.mesh) (keys : p.KeyValues) (m : Sources z P)
    (K : Fin D.mesh.count) (b : PaperVar l (read cell v.val) D same K)
    (tag : z.reason (nativeCell l (read cell v.val) D same K) (datumEquiv l (read cell v.val) D same K b) = .unused)
    (pass : ∀ r ∈ unusedRegions p cell tree (nativeCell l (read cell v.val) D same K)
      (datumEquiv l (read cell v.val) D same K b), ∀ ε > 0, r.Mem v.val (tests (fun _ => 0) ε)) :
    TreeRowConditions.UnusedChecks
      (TreeRowConditions.decodeRows _ _ (z.decodePacked cell tree m v.val D same keys)) K b := by
  let w := read cell v.val
  let R := l.decodeWithPins w D same
  let K' := nativeCell l w D same K
  let a := datumEquiv l w D same K b
  let rows := z.decodePacked cell tree m v.val D same keys
  let W := TreeRowConditions.decodeRows _ _ rows
  have form := unusedForms_of_mem p cell tree K' a v.val pass
  have addr := datum_address l w D same K b
  have zeroVec : W.rowVec K b = 0 := by
    funext j
    exact (packedRow_paper l w D same p tree v.val keys rows K b j).symm.trans
      (z.unusedVector_of_witness tree v K' a tag j)
  refine ⟨vectorPasses_of_equal W K b 0 zeroVec, cellRowPasses_zero _ ?_, cellRowPasses_zero _ ?_, ?_⟩
  · intro x
    have h := cellForm_paper p cell tree v.val D same keys K (.inl (.inl b)) x
    let j := l.paperRow w D same K x
    have eq := congrArg (fun i => read (cell.pipeMaps (l.cellForm K')) v.val (pairCoord i j)) addr
    exact h.symm.trans (eq.trans (form j).1)
  · intro x
    have h := cellForm_paper p cell tree v.val D same keys K x (.inl (.inl b))
    let j := l.paperRow w D same K x
    have eq := congrArg (fun i => read (cell.pipeMaps (l.cellForm K')) v.val (pairCoord j i)) addr
    exact h.symm.trans (eq.trans (form j).2)
  · intro j d equal
    obtain ⟨j',d',credit⟩ := credit_embedding_at (l := l) w D same j d
    have reject := of_decide_eq_true (unusedCredit_of_mem p cell tree K' a v.val pass) j' d'
    apply reject
    rw [← credit, ← datum_embedding l w D same K b]
    exact congrArg (fun z : Σ K : Fin D.mesh.count, CellVar D.mesh K (R.layouts K) =>
      l.paperEmbedding w D same ⟨z.1,.inl (.inl z.2)⟩) equal

end
end AlpogeBuckmaster.Translation.TreeRowNative
