import Translation.CellReductionNativeEnclosure
import Translation.CellReductionNativeScalars
import Translation.CellReductionOffset
import Translation.InstanceScalarsRetention

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation
open InstanceData.Reduction (Layout parameters)
open InstanceData.Reduction
open InstanceData.Reduction.Native (Sources)
noncomputable section

variable (s : Layout n width c e m) (extra : ℕ) (a : Programs (Data s extra) n (parameters s))
  (reps : Finset (ℤ × ℤ)) (k : SecantTable s.weights.bounds.labels)
  (src : Sources s (Data s extra)) (shells : ℕ)
  (offset : TensorMap [Data s extra] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])

/-- The scalar and enclosure conclusions apply to one layer decoded from
the cell tensor, with the same finite defect and offset entries. -/
theorem native_scalars_of_enclosure (w : (withEnclosure s extra a reps k).witness) :
    let source := nativeSources s extra src
    let v := instanceWitness (cellsOfEnclosure s extra a reps k w)
    let B := Native.entries s source shells offset w.val
    let seed := Native.decodedData s source w.val reps B.offset
    let count := Native.mesh_count s source w.val reps B.offset
    let scalar := InstanceScalars.decodedData s v reps seed count B
    let D := Native.decodePacked s source shells offset w.val reps
    scalar = D ∧
      (CertificateScalars.installData (InstanceScalars.shape s) (InstanceScalars.rawShape s v.val) scalar).cert =
        D.cert := by
  intro source v B seed count scalar D
  have same : (InstanceScalars.instanceWitness s v).val = source.data w.val := by
    change (reductionWitness (cellsOfEnclosure s extra a reps k w)).val =
      PotentialEntry.read (reductionInput s extra) (cellsOfEnclosure s extra a reps k w).val
    exact reductionWitness_val _
  have replay : scalar = D :=
    Native.scalar_replay_eq s source w.val v same reps B
  exact ⟨replay, (InstanceScalars.install_cert_eq s v reps seed count B).trans
    (congrArg (fun d : CellLayerData (parameters s) (Fin c) e m => d.cert) replay)⟩

/-- The offset checks retain the cell tensor and the exact certificate layer
already shared by its enclosure and scalar checks. -/
theorem native_scalars_of_offset (w : (withOffset s extra a reps k src shells offset).witness) :
    let source := nativeSources s extra src
    let v := instanceWitness (cellsOfEnclosure s extra a reps k (enclosureOfOffset s extra a reps k src shells offset w))
    let B := Native.entries s source shells offset w.val
    let seed := Native.decodedData s source w.val reps B.offset
    let count := Native.mesh_count s source w.val reps B.offset
    let scalar := InstanceScalars.decodedData s v reps seed count B
    let D := Native.decodePacked s source shells offset w.val reps
    scalar = D ∧
      (CertificateScalars.installData (InstanceScalars.shape s) (InstanceScalars.rawShape s v.val) scalar).cert =
        D.cert :=
  native_scalars_of_enclosure s extra a reps k src shells offset (enclosureOfOffset s extra a reps k src shells offset w)

end
end AlpogeBuckmaster.Translation.CellReduction
