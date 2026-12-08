import Translation.InstanceDataReductionNativePacked
import Translation.ReductionEntriesInclusion

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation
open PotentialEntry (read)
open ShiftEnclosure (packedEntry)
open private entries_prefix from Translation.InstanceDataReductionNativePacked
open private scalarCoord from Translation.AdjointInclusionCandidate
open private shiftInput rootInput shiftInput_read rootInput_read pair_input actual_offset shifted_fields
  offsetSum_congr linked_offset_eq from Translation.ReductionEntriesInclusion
open private capMap_read from Translation.AdjointDefectScalars
noncomputable section

section

variable (s : Layout n width c e m) (a : Sources s P) (shells : ℕ)
  (offset : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])
  (w : Tensor P) (reps : Finset (ℤ × ℤ))

private theorem inclusion_shift :
    read (shiftInput (entriesLayout s a shells offset)) w = shift s (a.data w) := by
  rw [shiftInput_read, entries_prefix, ReductionStiffOffset.shiftInput_read]

private theorem active_fields :
    let t := (rowLayout s).rowShift.shift
    let sh := shift s (a.data w)
    let d := (decodePacked s a shells offset w reps).cert
    d.adjointSet = ShiftEnclosure.adjoints t ∧
      d.radius = (fun i => packedEntry sh (ShiftEnclosure.offRadius t) i.val) ∧
      d.scale = (fun i => packedEntry sh (ShiftEnclosure.offScale t) i.val) ∧
      d.stiffRadius = packedEntry sh 0 ScalarField.stiffRadius.column :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem replay_offset (j : Fin (parameters s)) :
    let d := (decodePacked s a shells offset w reps).cert
    d.adjointOffset j = offsetSum d (entries s a shells offset w).offset j := by
  let B := entries s a shells offset w
  let D := decodedData s a w reps B.offset
  let cells := mesh_count s a w reps B.offset
  have h := linked_offset_eq s.base (root s (a.data w)) reps (Reduction.ambient s (a.data w) D cells) cells B j
  dsimp only at h
  rw [entries_retained s a shells offset w] at h
  exact h

set_option maxHeartbeats 450000 in
private theorem offset_matches (pairing : TensorMap [P] [ReductionActuatorPairing.Data s.base degree]) (j : Fin (parameters s)) :
    let l := entriesLayout s a shells offset
    let il := ReductionEntriesPacked.inclusionLayout l pairing
    read (il.offset j) w scalarCoord = (decodePacked s a shells offset w reps).cert.adjointOffset j := by
  intro l il
  let B := entries s a shells offset w
  let D := decodedData s a w reps B.offset
  let cells := mesh_count s a w reps B.offset
  let q := (ReductionEntriesPacked.dataWithScalars l w reps D cells).cert
  let d := (decodePacked s a shells offset w reps).cert
  obtain ⟨ad, r, sc, st⟩ := active_fields s a shells offset w reps
  have b := shifted_fields l w reps D cells
  dsimp only at b
  rw [inclusion_shift s a shells offset w] at b
  obtain ⟨ad', r', sc', st'⟩ := b
  calc
    _ = offsetSum q B.offset j := actual_offset l w reps D cells j
    _ = offsetSum d B.offset j := offsetSum_congr B.offset j
      (ad'.trans ad.symm) (r'.trans r.symm) (sc'.trans sc.symm) (st'.trans st.symm)
    _ = _ := (replay_offset s a shells offset w reps j).symm

set_option maxHeartbeats 450000 in
/-- All inclusion residual arguments are the exact projected columns of the
native layer and the same actuator-pairing cap table. -/
theorem scalar_inclusion_matches
    (pairing : TensorMap [P] [ReductionActuatorPairing.Data s.base degree]) :
    let l := entriesLayout s a shells offset
    let t := OffsetEnclosure.shiftLayout s.base.base.base
    let d := (decodePacked s a shells offset w reps).cert
    AdjointInclusionCandidate.Matches t (ReductionEntriesPacked.inclusionLayout l pairing) w d
      (ReductionActuatorPairing.cap s.base degree (read pairing w)) := by
  intro l t d
  obtain ⟨active, radius, scale, _⟩ := active_fields s a shells offset w reps
  refine ⟨active, pair_input l pairing w, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    change read ((rootInput l).pipeMaps
      (AdjointInclusionCandidate.quadraticCharge s.base j)) w scalarCoord = d.adjointQuad j
    rw [PotentialEntry.read_pipe, rootInput_read, entries_prefix]
    exact AdjointInclusionCandidate.quadraticCharge_eval s.base (root s (a.data w)) j
  · intro j
    change read (AdjointDefectScalars.capMap a.adjointDefects j .total) w scalarCoord = d.adjointDefect j
    rw [capMap_read]
    rfl
  · intro j _
    exact offset_matches s a shells offset w reps pairing j
  · intro j
    change packedEntry (read (shiftInput l) w) (ShiftEnclosure.offScale t) j.val = d.scale j
    rw [inclusion_shift s a shells offset w]
    exact (congrFun scale j).symm
  · intro j
    change packedEntry (read (shiftInput l) w) (ShiftEnclosure.offRadius t) j.val = d.radius j
    rw [inclusion_shift s a shells offset w]
    exact (congrFun radius j).symm
  · change packedEntry (read (shiftInput l) w) 0 ScalarField.sizeBound.column = d.sizeBound
    rw [inclusion_shift s a shells offset w]
    rfl
  · change packedEntry (read (shiftInput l) w) 0 ScalarField.multiplierWeight.column = d.multiplierWeight
    rw [inclusion_shift s a shells offset w]
    rfl

end

/-- The checked finite inclusion test applies to the native record used by
the cumulative cell and reduction proofs. -/
theorem scalar_inclusion_residual (s : Layout n width c e m) (a : Sources s P) (shells : ℕ)
    (offset : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])
    (pairing : TensorMap [P] [ReductionActuatorPairing.Data s.base degree])
    (base : Certificate P (R0 :: ts))
    (v : (ReductionEntriesPacked.inclusionCertificate (entriesLayout s a shells offset) pairing base).witness)
    (reps : Finset (ℤ × ℤ))
    (admit : ∀ ε : ℝ, 0 < ε → ∃ x : Tuple Tensor ts, base.premise.Mem v.val (.cons (fun _ => ε) x)) :
    let d := (decodePacked s a shells offset v.val reps).cert
    let cap := ReductionActuatorPairing.cap s.base degree (read pairing v.val)
    ∀ j ∈ d.adjointSet, ∀ ε > 0, allPositive [[]]
      ((CertificateScalars.adjointInclusion (parameters s)).eval
        (CertificateScalars.adjointInclusionArgsFor d j (fun i => cap i j) ε)) :=
  (AdjointInclusionCandidate.residual_of_witness _ _ base v _ _
    (scalar_inclusion_matches s a shells offset v.val reps pairing) admit).2

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
