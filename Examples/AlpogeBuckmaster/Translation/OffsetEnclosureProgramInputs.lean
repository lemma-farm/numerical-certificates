import Certificate.OffsetEnclosurePrograms
import Translation.OffsetEnclosureFields
import Auxiliary.OffsetEnclosurePairs
import Translation.ReductionStiffOffset

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates RealNode Breakdown
open Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open InstantiationCandidate (Layout)
open ShiftEnclosure (vectorTensor packedEntry)
open PotentialEntry (read read_pipe)
open private one from Translation.AppendBlock
open private dataMap from Certificate.AppendBlock
open private dataMap_eval from Auxiliary.OffsetEnclosureCandidate
open private multiplierRow from Certificate.OffsetEnclosurePairs
open private multiplierRow_eval multiplierSlice from Auxiliary.OffsetEnclosurePairs
open private multiplier_eval from Translation.ReductionStiffOffset
noncomputable section

theorem shapePrefix_read (s : Layout n) (w : Tensor (ReductionCandidate.Data s)) :
    read (shapePrefix s) w = AdjointCandidate.baseData s.base
      (InstantiationCandidate.baseData s (ReductionCandidate.core s w)) := by
  rw [shapePrefix, read_pipe]
  change AdjointCandidate.baseData s.base (adjointPrefix s w) = _
  rw [adjointPrefix_eq]

theorem frequencyTable_read (s : Layout n) (w : Tensor (ReductionCandidate.Data s)) :
    read (frequencyTable s) w = LinkedInstantiation.freqTable s (ReductionCandidate.core s w) := by
  rw [frequencyTable, read_pipe, shapePrefix_read]
  rfl

set_option maxHeartbeats 600000 in
theorem frequencyRow_eq (s : Layout n) (w : Tensor (ReductionCandidate.Data s))
    (i : ℕ) (q : Fin (count s) → ℝ) (t : ℝ) (y : Space) :
    (frequencyRow s i).eval (fieldInput s w q t y) = .cons (scalar (packedEntry
      (LinkedInstantiation.freqTable s (ReductionCandidate.core s w)) 0 (ShapeValues.shiftWidth (shiftLayout s) + i))) .nil := by
  unfold frequencyRow
  erw [dataMap_eval, TensorMap.pipeMaps_eval, one ((frequencyTable s).eval (.cons w .nil))]
  have read := frequencyTable_read s w
  change ((frequencyTable s).eval (.cons w .nil)).get .here = _ at read
  erw [read]
  let input : Tuple Tensor [ShapeValues.Data (shiftLayout s)] :=
    .cons (LinkedInstantiation.freqTable s (ReductionCandidate.core s w)) .nil
  change Tuple.cons ((ShiftEnclosure.readAt .here (ShapeValues.shiftWidth (shiftLayout s) + i)).eval input) .nil = _
  congr 1
  funext o
  exact ShiftEnclosure.readAt_eval .here _ _ o

set_option maxHeartbeats 650000 in
theorem frequencyAt_eq (s : Layout n) (w : Tensor (ReductionCandidate.Data s))
    (q : Fin (count s) → ℝ) (t : ℝ) (y : Space) :
    let f := LinkedInstantiation.freqTable s (ReductionCandidate.core s w)
    (frequencyAt s).eval (fieldInput s w q t y) = .cons
      (scalar (ShapeValues.frequencyCentre (shiftLayout s) f + ∑ i, q i * ShapeValues.frequencyTangent (shiftLayout s) f i)) .nil := by
  intro f
  unfold frequencyAt
  erw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, dataMap_eval, one ((frequencyTable s).eval (.cons w .nil))]
  have read := frequencyTable_read s w
  change ((frequencyTable s).eval (.cons w .nil)).get .here = f at read
  erw [read]
  let vals := (ShapeValues.frequency (shiftLayout s)).eval (.cons f (.cons (fun u => q (u 0)) .nil))
  change vals = _
  rw [one vals]
  congr 1
  funext o
  have eq : o = scalarCoord := by funext i; exact Fin.elim0 i
  rw [eq]
  exact inv_injective (ShapeValues.periodAt_affine (shiftLayout s) f q)

theorem multiplierRow_eq (s : Layout n) (w : Tensor (ReductionCandidate.Data s))
    (off : ℕ) (fits : off + count s ≤ ReductionCandidate.linksWidth s)
    (q : Fin (count s) → ℝ) (t : ℝ) (y : Space) :
    (dataMap (multiplierRow s off) (Query s)).eval (fieldInput s w q t y) =
      .cons (fun u : Coord [count s] => packedEntry (ReductionCandidate.links s w) off (u 0).val) .nil := by
  erw [dataMap_eval, multiplierRow_eval]
  congr 1
  funext u
  have eta : vecCoord (u 0) = u := by funext i; exact Fin.cases rfl (fun j => Fin.elim0 j) i
  rw [← eta]
  exact ShiftEnclosure.slice_packedEntry (.here : Slot [AdjointLinks.Coefficients (count s)] _) _ off fits (u 0)

theorem multiplierAt_eq (s : Layout n) (w : Tensor (ReductionCandidate.Data s))
    (q : Fin (count s) → ℝ) (t : ℝ) (y : Space) :
    let c := ReductionCandidate.links s w
    (multiplierAt s).eval (fieldInput s w q t y) = .cons (fun u : Coord [count s] =>
      AdjointLinks.multCentre c (u 0) + ∑ i, q i * AdjointLinks.multTangent c i (u 0)) .nil := by
  intro c
  unfold multiplierAt
  erw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, dataMap_eval]
  let x := (ReductionStiffOffset.multiplier (count s)).eval
    (.cons c (.cons (fun u => q (u 0)) .nil))
  change x = _
  rw [one x]
  congr 1
  funext u
  have eta : vecCoord (u 0) = u := by funext j; exact Fin.cases rfl (fun i => Fin.elim0 i) j
  rw [← eta]
  exact multiplier_eval c (fun v => q (v 0)) (u 0)

end
end AlpogeBuckmaster.Translation.OffsetEnclosure
