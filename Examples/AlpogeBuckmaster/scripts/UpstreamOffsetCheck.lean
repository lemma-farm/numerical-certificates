import UpstreamEnclosureInstanceCheck
import UpstreamOffsetSymmetries
import Translation.CellReductionNativeEnclosure
import Translation.CellReductionOffset
import Translation.InstanceDataReductionNativeOffsetSound

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.CellReduction.Instantiation
open InstanceData.Reduction (Layout parameters)
open WeightEnclosure.Cumulative (EnclosureChecks)
noncomputable section

attribute [local irreducible] withOffset withEnclosure ReductionOffset.checkedPrograms
  ReductionAdjoint.certificate LinkedPotentials.certificate RowFamily.certificate CellMesh.certificate
  Region.Mem

set_option maxHeartbeats 1800000 in
/-- A packed witness supplies the earlier native checks and the offset
expansion on the same decoded paper data. -/
theorem native_offset_checked
    (s : Layout n width c e m) (extra : ℕ) (a : Programs (Data s extra) n (parameters s))
    (reps : Finset (ℤ × ℤ)) (k : SecantTable s.weights.bounds.labels)
    (src : InstanceData.Reduction.Native.Sources s (Data s extra)) (shells : ℕ)
    (offset : TensorMap [Data s extra] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])
    (globalError : TensorMap [Data s extra] [R0])
    (w : (withOffset s extra a reps k src shells offset).witness) :
      let source := nativeSources s extra src
      let u := source.data w.val
      let b := InstanceData.Reduction.Native.entries s source shells offset w.val
      let d := InstanceData.Reduction.Native.decodePacked s source shells offset w.val reps
      let N := ReductionNumbers.decode s.base (InstanceData.Reduction.root s u) globalError w.val
      EnclosureChecks d (InstanceData.Reduction.instanceData s u) N b ∧ a.Checked w.val ∧
        IsOffsetExpansionEntry d b.profile b.pressure b.adjointFields b.offset := by
  let previous := enclosureOfOffset s extra a reps k src shells offset w
  have earlier := native_enclosure_of_witness s extra a reps k previous src shells offset globalError
    (WeightEnclosure.Cumulative.enclosureChecks_checked s reps k.layout
      (enclosureOfCells s extra a reps k previous))
  refine ⟨earlier.1, earlier.2, ?_⟩
  exact InstanceData.Reduction.Native.offsetExpansion_of_witness s (nativeSources s extra src) shells offset w.val reps
    (offsetOfEnclosure s extra a reps k src shells offset w)
    (offsetData_eq s extra a reps k src shells offset w)
    ProfileField.agreesWithPaper_of_witness OffsetEnclosure.profileSymmetries_checked
    earlier.1.reduction.base.instantiation

/-- info: 'AlpogeBuckmaster.Translation.CellReduction.native_offset_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_offset_checked

end
end AlpogeBuckmaster.Translation.CellReduction
