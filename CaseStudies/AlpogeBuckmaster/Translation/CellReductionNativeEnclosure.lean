import Translation.CellReductionEnclosure
import Translation.EnclosureChecks
import Translation.CellCalculusRecordReductionPreserve
import Translation.InstanceDataReductionNativePacked

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open InstanceData.Reduction (Layout parameters)
open WeightEnclosure.Cumulative (EnclosureChecks)

noncomputable section

/-- Replacing the cell charges with their decoded corner tables preserves
the enclosure clauses along with the reduction and instance proofs. -/
theorem enclosure_on_charged_cells (l : CellCalculusRecord.FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    {X : Instance.InstanceData k C e m} {N : CoerciveNumbers} {B : ReductionEntries k}
    (h : EnclosureChecks D X N B) : EnclosureChecks (l.withCharges w D same) X N B := by
  obtain ⟨prior, inst, mode⟩ := l.prior_of_charges w D same h.reduction h.instance_entry h.mode_class
  exact ⟨prior,inst,mode,h.enclosure_numbers⟩

/-- The instance prefix is fixed by the cell/weight join. All additional native
views, including the exterior, actuator and defect data, read the same parent. -/
def nativeSources (s : Layout n width c e m) (extra : ℕ)
    (a : InstanceData.Reduction.Native.Sources s (Data s extra)) :
    InstanceData.Reduction.Native.Sources s (Data s extra) :=
  { a with reduction := reductionInput s extra }

variable (s : Layout n width c e m) (extra : ℕ) (a : Programs (Data s extra) n (parameters s))
  (reps : Finset (ℤ × ℤ)) (k : SecantTable s.weights.bounds.labels)

attribute [local irreducible] withEnclosure WeightEnclosure.Cumulative.withSecantCertificate
  WeightEnclosure.Cumulative.sharedPrograms Region.Mem

/-- Specialize enclosure soundness to the native data, entries and coercive
numbers. Every record in the conclusion is a projection of the given tensor. -/
theorem native_enclosure_of_witness
    (w : (withEnclosure s extra a reps k).witness)
    (src : InstanceData.Reduction.Native.Sources s (Data s extra)) (shells : ℕ)
    (offset : TensorMap [Data s extra] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])
    (globalError : TensorMap [Data s extra] [R0])
    (sound : ∀ (d : CellLayerData (parameters s) (Fin c) e m) (count : d.mesh.count = n)
      (N : CoerciveNumbers) (B : ReductionEntries (parameters s)),
      let u := (enclosureOfCells s extra a reps k w).val
      let r := InstanceData.Reduction.root s u
      EnclosureChecks (InstanceData.Reduction.decodedData s u reps d count B)
        (InstanceData.Reduction.instanceData s u) (ReductionAdjoint.numbers s.base r N)
        (ReductionAdjoint.reduction s.base r B)) :
    let source := nativeSources s extra src
    let u := source.data w.val
    let b := InstanceData.Reduction.Native.entries s source shells offset w.val
    let d := InstanceData.Reduction.Native.decodePacked s source shells offset w.val reps
    let N := ReductionNumbers.decode s.base (InstanceData.Reduction.root s u) globalError w.val
    EnclosureChecks d (InstanceData.Reduction.instanceData s u) N b ∧ a.Checked w.val := by
  intro source u b d N
  let seed := InstanceData.Reduction.Native.decodedData s source w.val reps b.offset
  have prev := sound seed (InstanceData.Reduction.Native.mesh_count s source w.val reps b.offset) N b
  change EnclosureChecks d (InstanceData.Reduction.instanceData s u)
    (ReductionAdjoint.numbers s.base (InstanceData.Reduction.root s u) N)
    (ReductionAdjoint.reduction s.base (InstanceData.Reduction.root s u) b) at prev
  have entries : ReductionAdjoint.reduction s.base (InstanceData.Reduction.root s u) b = b :=
    InstanceData.Reduction.Native.entries_retained s source shells offset w.val
  rw [entries, ReductionNumbers.retained] at prev
  exact ⟨prev, checked_of_witness (cellsOfEnclosure s extra a reps k w)⟩

end
end AlpogeBuckmaster.Translation.CellReduction
