import Translation.TreeRowNativeChecks
import Translation.TreeRowNativeLeafIndices
import Translation.TreeRowNativeEvalCell

namespace AlpogeBuckmaster.Translation.TreeRowNative
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell Assembly CellCalculus
open CellCalculusRecord (FiniteLayout NativeVar)
open TreeCandidate.Program
noncomputable section

variable {n k : ℕ} {P Q : TensorTy} {shift : RowShift.Layout n}
  {l : FiniteLayout Q shift k} {p : TreeCandidate.Static.Plan l}

set_option maxHeartbeats 600000 in
/-- Replay the leaf branch using the checked native indices and the exact packed embedding. -/
theorem leafChecks_of_mem (z : Plan p) (tree : Values P p.Data) (v : (z.partCertificate tree).witness)
    (w : Tensor Q) (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh) (keys : p.KeyValues)
    (d : TreeCandidate.Tables (p.realize w D same keys))
    (rows : TreeRowConditions.RowLayout (p.realize w D same keys) d)
    (K : Fin D.mesh.count) (target source : PaperVar l w D same K) (conj : Bool) (parts : Parts p.slaved)
    (tag : z.reason (nativeCell l w D same K) (datumEquiv l w D same K target) =
      .leaf conj (datumEquiv l w D same K source) parts)
    (rowLink : ∀ j : Fin p.slaved, (TreeRowConditions.decodeRows _ d rows).rowVec K target j =
      read (packedRow p tree (nativeCell l w D same K) (datumEquiv l w D same K target)) v.val (pairCoord (0 : Fin 1) j))
    (pass : (leafRegion (P := P) p (nativeCell l w D same K) (datumEquiv l w D same K target)
      (datumEquiv l w D same K source) conj parts).Mem v.val (tests (fun _ => 0) 1)) :
    TreeRowConditions.LeafChecks (TreeRowConditions.decodeRows _ d rows) K target conj source parts.1 parts.2 := by
  let K' := nativeCell l w D same K
  let e := datumEquiv l w D same K
  let W := TreeRowConditions.decodeRows _ d rows
  obtain ⟨direct, opposite, re, hre, him, zero⟩ := leafMetadata_of_mem p K' (e target) (e source) conj parts v.val pass
  refine ⟨fun h => e.injective (direct h), ?_, re, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨label,indices⟩ := opposite h
    have neg := (datum_label l w D same K source).symm.trans
      (label.trans (congrArg Neg.neg (datum_label l w D same K target)))
    exact ⟨neg, conjugateGeometry (l := l) w D same K target.1.1 source.1.1,
      conjugateIndices_paper l w D same K target source indices⟩
  · intro j hj
    have h := hre j hj
    exact ⟨evalCell_paper p w D same keys K source j h.1,h.2⟩
  · intro j hj
    have h := him j hj
    exact ⟨evalCell_paper p w D same keys K source j h.1,h.2⟩
  · intro h
    exact (datum_label l w D same K target).symm.trans (zero h)
  · apply vectorPasses_of_equal
    funext j
    exact (rowLink j).trans (z.leafVector_of_witness tree v K' (e target) (e source) conj parts tag j)

end
end AlpogeBuckmaster.Translation.TreeRowNative
