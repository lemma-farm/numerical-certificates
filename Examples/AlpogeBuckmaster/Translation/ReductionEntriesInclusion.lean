import Translation.AdjointInclusionViews
import Translation.ReductionEntriesPacked
import Translation.ReductionStiffOffset
import Translation.CertificateScalarsData

namespace AlpogeBuckmaster.Translation.ReductionEntriesPacked

open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.CellReduction.Instantiation
open PotentialEntry (read read_pipe)
open ShiftEnclosure (packedEntry)
open private extensionInput_eval from Translation.OffsetEnclosureView
open private withQuad from Translation.ReductionAdjoint
open private reductionView_read from Translation.OffsetEnclosureReduction
open private capMap_read from Translation.AdjointDefectScalars
open private scalarCoord from Translation.AdjointInclusionCandidate
noncomputable section

private def rootInput {s : ReductionAdjoint.Layout n} {m : ℕ} (l : Layout P s m) :
    TensorMap [P] [ReductionAdjoint.Data s] :=
  l.reduction.pipeMaps (AppendBlock.prefixMap (ReductionOffset.width s) (OffsetEnclosure.blockWidth (count s) m))

private def offsetInput {s : ReductionAdjoint.Layout n} {m : ℕ} (l : Layout P s m) :
    TensorMap [P] [OffsetEnclosure.Data s.base.base m] :=
  l.reduction.pipeMaps (OffsetEnclosure.extensionInput s.base.base m (ReductionOffset.reductionView s))

private def shiftInput {s : ReductionAdjoint.Layout n} {m : ℕ} (l : Layout P s m) :
    TensorMap [P] [ShiftEnclosure.Data (OffsetEnclosure.shiftLayout s.base.base)] :=
  let r := s.base.base
  (offsetInput l).pipeMaps
    ((AppendBlock.prefixMap (OffsetEnclosure.baseWidth r) (OffsetEnclosure.blockWidth (count s) m)).pipeMaps
      (OffsetEnclosure.shiftInput r))

/-- The inclusion test reads every charge from its actual packed decoder. The
pairing view can project a later polynomial suffix of the same parent. -/
def inclusionLayout {s : ReductionAdjoint.Layout n} {m degree : ℕ} (l : Layout P s m)
    (pairing : TensorMap [P] [ReductionActuatorPairing.Data s degree]) :
    AdjointInclusionCandidate.Layout P (OffsetEnclosure.shiftLayout s.base.base) where
  shift := shiftInput l
  pairs := fun j => pairing.pipeMaps (AdjointInclusionCandidate.pairCaps s degree j)
  quadratic := fun j => (rootInput l).pipeMaps (AdjointInclusionCandidate.quadraticCharge s j)
  defect := fun j => AdjointDefectScalars.capMap l.defect j .total
  offset := fun j => (offsetInput l).pipeMaps
    ((OffsetEnclosure.offsetCharges s.base.base m).pipeMaps (AdjointInclusionCandidate.coordinate j))

/-- Apply the shared scalar overlay before installing the same derived offset
and adjoint fields as the ordinary B-free decoder. -/
def dataWithScalars {s : ReductionAdjoint.Layout n} {m : ℕ} (l : Layout P s m) (w : Tensor P)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (count s) C nE nM) (size : D.mesh.count = n) :=
  let sh := read (shiftInput l) w
  let E := {D with cert := CertificateScalars.withScalars (fun f => packedEntry sh 0 f.column) D.cert}
  decodedData l w reps E size

private theorem offsetInput_read {s : ReductionAdjoint.Layout n} {m : ℕ} (l : Layout P s m) (w : Tensor P) :
    read (offsetInput l) w = OffsetEnclosure.extensionData s.base.base m
      (ReductionOffset.reductionView s) (read l.reduction w) := by
  rw [offsetInput, read_pipe, PotentialEntry.read, extensionInput_eval]
  rfl

private theorem shiftInput_read {s : ReductionAdjoint.Layout n} {m : ℕ} (l : Layout P s m) (w : Tensor P) :
    read (shiftInput l) w = read (OffsetEnclosure.shiftInput s.base.base)
      (ReductionAdjoint.reductionData s (ReductionOffset.baseData s m (read l.reduction w))) := by
  simp only [shiftInput, read_pipe, offsetInput_read]
  change read (OffsetEnclosure.shiftInput s.base.base) (OffsetEnclosure.baseData _ _
    (OffsetEnclosure.extensionData _ _ (ReductionOffset.reductionView s) (read l.reduction w))) = _
  rw [OffsetEnclosure.extensionData_base]
  change read (OffsetEnclosure.shiftInput s.base.base)
    (read (ReductionOffset.reductionView s) (ReductionOffset.baseData s m (read l.reduction w))) = _
  rw [reductionView_read]

private theorem shifted_fields {s : ReductionAdjoint.Layout n} {m : ℕ} (l : Layout P s m) (w : Tensor P)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (count s) C nE nM) (size : D.mesh.count = n) :
    let t := OffsetEnclosure.shiftLayout s.base.base
    let v := read (shiftInput l) w
    let d := (dataWithScalars l w reps D size).cert
    d.adjointSet = ShiftEnclosure.adjoints t ∧
    d.radius = (fun i => packedEntry v (ShiftEnclosure.offRadius t) i.val) ∧
    d.scale = (fun i => packedEntry v (ShiftEnclosure.offScale t) i.val) ∧
    d.stiffRadius = packedEntry v 0 ScalarField.stiffRadius.column := by
  simp only [shiftInput_read, ReductionStiffOffset.shiftInput_read]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem offsetSum_congr {a b : ExtendedCertificateData k} (O : OffsetExpansionEntry k) (j : Fin k)
    (active : a.adjointSet = b.adjointSet) (radius : a.radius = b.radius) (scale : a.scale = b.scale)
    (stiff : a.stiffRadius = b.stiffRadius) : offsetSum a O j = offsetSum b O j := by
  simp only [offsetSum,coordRadius,active,radius,scale,stiff]

private theorem actual_offset {s : ReductionAdjoint.Layout n} {m : ℕ} (l : Layout P s m) (w : Tensor P)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (count s) C nE nM) (size : D.mesh.count = n)
    (j : Fin (count s)) :
    let d := (dataWithScalars l w reps D size).cert
    read ((offsetInput l).pipeMaps ((OffsetEnclosure.offsetCharges s.base.base m).pipeMaps
      (AdjointInclusionCandidate.coordinate j))) w scalarCoord = offsetSum d (decode l w).offset j := by
  let r := s.base.base
  let t := OffsetEnclosure.shiftLayout r
  let v := read l.reduction w
  let u := OffsetEnclosure.extensionData r m (ReductionOffset.reductionView s) v
  let d := (dataWithScalars l w reps D size).cert
  let O := (decode l w).offset
  have packed : OffsetEnclosure.withPackedOffset r m u O = O := rfl
  have sh : read (OffsetEnclosure.shiftInput r) (OffsetEnclosure.baseData r m u) = read (shiftInput l) w := by
    simp only [shiftInput, read_pipe, offsetInput_read]
    rfl
  have value := OffsetEnclosure.offsetCharges_eval r m u d O j
  rw [packed, sh, Offset.offset_eq] at value
  obtain ⟨active, radius, scale, stiff⟩ := shifted_fields l w reps D size
  simp only [read_pipe, offsetInput_read, AdjointInclusionCandidate.coordinate_eval]
  exact value.trans (offsetSum_congr O j active.symm radius.symm scale.symm stiff.symm)

private theorem rootInput_read {s : ReductionAdjoint.Layout n} {m : ℕ}
    (l : Layout P s m) (w : Tensor P) :
    read (rootInput l) w = ReductionOffset.baseData s m (read l.reduction w) := by
  rw [rootInput, read_pipe]
  rfl

private theorem pair_input {s : ReductionAdjoint.Layout n} {m degree : ℕ} (l : Layout P s m)
    (pairing : TensorMap [P] [ReductionActuatorPairing.Data s degree]) (w : Tensor P) (i j : Fin (count s)) :
    read ((inclusionLayout l pairing).pairs j) w (vecCoord i) =
      ReductionActuatorPairing.cap s degree (read pairing w) i j := by
  let col := AdjointInclusionCandidate.pairCaps s degree j
  calc
    _ = read col (read pairing w) (vecCoord i) := congrFun (read_pipe pairing col w) _
    _ = _ := AdjointInclusionCandidate.pairCaps_eval s degree (read pairing w) i j

private theorem quadratic_input {s : ReductionAdjoint.Layout n} {m : ℕ} (l : Layout P s m) (w : Tensor P)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (count s) C nE nM) (size : D.mesh.count = n) (j : Fin (count s)) :
    read ((rootInput l).pipeMaps (AdjointInclusionCandidate.quadraticCharge s j)) w scalarCoord =
      (dataWithScalars l w reps D size).cert.adjointQuad j := by
  let v := ReductionOffset.baseData s m (read l.reduction w)
  let col := AdjointInclusionCandidate.quadraticCharge s j
  calc
    _ = read col (read (rootInput l) w) scalarCoord := congrFun (read_pipe (rootInput l) col w) _
    _ = read col v scalarCoord := congrArg (fun x => read col x scalarCoord) (rootInput_read l w)
    _ = _ := AdjointInclusionCandidate.quadraticCharge_eval s v j

set_option maxHeartbeats 500000 in
/-- The hypotheses of the packed inclusion test follow from the source
projections and the exact offset identity of the paper's offset entry. -/
theorem inclusion_matches {s : ReductionAdjoint.Layout n} {m degree : ℕ} (l : Layout P s m)
    (pairing : TensorMap [P] [ReductionActuatorPairing.Data s degree]) (w : Tensor P)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (count s) C nE nM) (size : D.mesh.count = n)
    (offset_eq : let d := (dataWithScalars l w reps D size).cert
      ∀ j ∈ d.adjointSet, d.adjointOffset j = offsetSum d (decode l w).offset j) :
    AdjointInclusionCandidate.Matches (OffsetEnclosure.shiftLayout s.base.base) (inclusionLayout l pairing) w
      (dataWithScalars l w reps D size).cert (ReductionActuatorPairing.cap s degree (read pairing w)) := by
  obtain ⟨active,radius,scale,_⟩ := shifted_fields l w reps D size
  refine ⟨active, pair_input l pairing w, quadratic_input l w reps D size, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · intro j
    change read (AdjointDefectScalars.capMap l.defect j .total) w scalarCoord = _
    rw [capMap_read]
    exact (total_eq l w reps _ size j).symm
  · intro j hj
    exact (actual_offset l w reps D size j).trans (offset_eq j hj).symm
  · intro j
    exact (congrFun scale j).symm
  · intro j
    exact (congrFun radius j).symm

private theorem reduction_offset_eq (s : InstantiationCandidate.Layout n)
    (w : Tensor (ReductionCandidate.Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (ReductionCandidate.parameters s) C nE nM) (size : D.mesh.count = n)
    (B : ReductionEntries (ReductionCandidate.parameters s)) (j : Fin (ReductionCandidate.parameters s)) :
    let d := (ReductionCandidate.decodedData s w reps D size B).cert
    d.adjointOffset j = offsetSum d (ReductionCandidate.reduction s w B).offset j := by
  let A := ReferenceInstantiation.dataWithPressure s (ReductionCandidate.reference s w) reps D size
    (InstantiationCandidate.decodePressure s (ReductionCandidate.core s w))
  let O := (ReductionCandidate.reduction s w B).offset
  exact AdjointLinks.offset_eq A (ReductionCandidate.links s w) O j

private theorem linked_offset_eq (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (count s) C nE nM)
    (size : D.mesh.count = n) (B : ReductionEntries (count s)) (j : Fin (count s)) :
    let d := (ReductionAdjoint.decodedData s w reps D size B).cert
    d.adjointOffset j = offsetSum d (ReductionAdjoint.reduction s w B).offset j := by
  let a := ReductionAdjoint.baseData s w
  let p := FrozenEnclosureCandidate.potentialData s.base a
  let E := ReductionAdjoint.ambientData s w D
  let F := FrozenEnclosureCandidate.withModel s.base.base (FrozenEnclosureCandidate.shiftTable s.base a) E
  let A := LinkedPotentials.pinAmbient s.base p F size
  let R := FrozenEnclosureCandidate.withModelNumbers s.base a (withQuad s w B)
  exact reduction_offset_eq s.base.base (ReductionAdjoint.reductionData s w) reps A size R j

/-- The scalar-overlaid data keep exactly the offset sum computed from the
decoded entries, even before the separate analytic offset bounds are used. -/
theorem offset_identity {s : ReductionAdjoint.Layout n} {m : ℕ} (l : Layout P s m) (w : Tensor P)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (count s) C nE nM) (size : D.mesh.count = n)
    (j : Fin (count s)) :
    let d := (dataWithScalars l w reps D size).cert
    d.adjointOffset j = offsetSum d (decode l w).offset j := by
  let r := read l.reduction w
  let pair := ReductionOffset.baseData s m r
  let sh := read (shiftInput l) w
  let E := {D with cert := CertificateScalars.withScalars (fun f => packedEntry sh 0 f.column) D.cert}
  let A := AdjointDefectScalars.withTotals l.defect w E
  let B := ReductionOffset.entriesInput s m r (decode l w)
  have h := linked_offset_eq s pair reps A size B j
  have same : (ReductionAdjoint.reduction s pair B).offset = (decode l w).offset :=
    congrArg ReductionEntries.offset (reduction_eq l w)
  dsimp only at h
  rw [same] at h
  exact h

theorem inclusion_matches_of_entries {s : ReductionAdjoint.Layout n} {m degree : ℕ} (l : Layout P s m)
    (pairing : TensorMap [P] [ReductionActuatorPairing.Data s degree]) (w : Tensor P)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (count s) C nE nM) (size : D.mesh.count = n) :
    AdjointInclusionCandidate.Matches (OffsetEnclosure.shiftLayout s.base.base) (inclusionLayout l pairing) w
      (dataWithScalars l w reps D size).cert (ReductionActuatorPairing.cap s degree (read pairing w)) :=
  inclusion_matches l pairing w reps D size (fun j _ => offset_identity l w reps D size j)

def inclusionCertificate {s : ReductionAdjoint.Layout n} {m degree : ℕ} (l : Layout P s m)
    (pairing : TensorMap [P] [ReductionActuatorPairing.Data s degree]) (base : Certificate P (R0 :: ts)) :
    Certificate P (R0 :: ts) :=
  AdjointInclusionCandidate.extend (OffsetEnclosure.shiftLayout s.base.base) (inclusionLayout l pairing) base

/-- The cumulative witness supplies the exact inclusion residual at every
active adjoint on the checked component-cap vector. -/
theorem inclusion_residual {s : ReductionAdjoint.Layout n} {m degree : ℕ} (l : Layout P s m)
    (pairing : TensorMap [P] [ReductionActuatorPairing.Data s degree]) (base : Certificate P (R0 :: ts))
    (w : (inclusionCertificate l pairing base).witness)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (count s) C nE nM) (size : D.mesh.count = n)
    (admit : ∀ ε : ℝ, 0 < ε → ∃ x : Tuple Tensor ts, base.premise.Mem w.val (.cons (fun _ => ε) x)) :
    let d := (dataWithScalars l w.val reps D size).cert
    let cap := ReductionActuatorPairing.cap s degree (read pairing w.val)
    ∀ j ∈ d.adjointSet, ∀ (ε : ℝ), 0 < ε →
      allPositive [[]] ((CertificateScalars.adjointInclusion (count s)).eval
        (CertificateScalars.adjointInclusionArgsFor d j (fun i => cap i j) ε)) := by
  let t := OffsetEnclosure.shiftLayout s.base.base
  let d := (dataWithScalars l w.val reps D size).cert
  let cap := ReductionActuatorPairing.cap s degree (read pairing w.val)
  exact (AdjointInclusionCandidate.residual_of_witness t (inclusionLayout l pairing) base w d cap
    (inclusion_matches_of_entries l pairing w.val reps D size) admit).2

end
end AlpogeBuckmaster.Translation.ReductionEntriesPacked
