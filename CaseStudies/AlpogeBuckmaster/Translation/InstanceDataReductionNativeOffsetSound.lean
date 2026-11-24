import Translation.InstanceDataReductionNativeOffsetFields
import Translation.InstanceDataReductionNativePacked
import Translation.OffsetEnclosurePaper

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.CellReduction.Instantiation
open PotentialEntry (read)
open private entries_prefix from Translation.InstanceDataReductionNativePacked
noncomputable section

attribute [local irreducible] OffsetEnclosure.extensionData OffsetEnclosure.baseData
  OffsetEnclosure.profile OffsetEnclosure.adjoints OffsetEnclosure.withPackedOffset
  OffsetEnclosure.linkedOffset InstantiationCandidate.decodePressure PotentialEntry.read ReductionEntriesPacked.decode
  ReductionOffset.checkedPrograms ReductionAdjoint.certificate FrozenEnclosureCandidate.certificate
  LinkedPotentials.certificate ReductionCandidate.certificate RowFamily.certificate CellMesh.certificate

private theorem offset_of_entryFields (d : CellLayerData k C e m) (B : ReductionEntries k)
    (R : ProfileShapeEntry k) (Pr : PressureShapeEntry k) (Z : AdjointShapeEntry k) (O : OffsetExpansionEntry k)
    (profile : R = B.profile) (pressure : Pr = B.pressure) (adjoint : Z = B.adjointFields) (offset : O = B.offset)
    (installed : {d with cert := Offset.withOffsetData d.cert B.offset} = d)
    (inst : InstantiationBounded d B.profile B.pressure B.adjointFields)
    (sound : d.cert.profile = R.field → d.cert.profileSecondDeriv = R.secondDeriv →
      (∀ q t y, d.cert.pressureGrad q t y = gradient
        (fun x => Pr.pressure R q t x - ‖d.cert.profile q t x‖ ^ 2 / 2) y) →
      IsOffsetExpansionEntry {d with cert := Offset.withOffsetData d.cert O} R Pr Z O) :
    IsOffsetExpansionEntry d B.profile B.pressure B.adjointFields B.offset := by
  subst R Pr Z O
  have h := sound (funext inst.1.profile_eq) (funext inst.1.profileSecondDeriv_eq) inst.2.1.pressureGrad_eq
  rwa [installed] at h

private def OffsetInstalled (d : CellLayerData k C e m) (B : ReductionEntries k) : Prop :=
  {d with cert := Offset.withOffsetData d.cert B.offset} = d

private theorem offsetInstalled_of_eq (d₀ d : CellLayerData k C e m) (B₀ B : ReductionEntries k)
    (layer : d₀ = d) (entries : B₀ = B) (h : OffsetInstalled d₀ B₀) : OffsetInstalled d B := by
  subst d B
  exact h

private def LayerFields (c : InstantiationCandidate.Layout n) (d : CellLayerData (OffsetEnclosure.count c) C e m)
    (b : Tensor (ReductionCandidate.Data c)) : Prop :=
  (∀ j ∈ d.cert.adjointSet, (OffsetEnclosure.shiftLayout c).adjoint j = true) ∧
  (∀ i j, d.cert.frame i j = OffsetEnclosure.sampledFrame c b (pairCoord i j)) ∧
  d.cert.params = OffsetEnclosure.defectDomain c b ∧ d.cert.actuator = OffsetEnclosure.actuatorModel c b

open OffsetEnclosure in
private def EntryFields (c : InstantiationCandidate.Layout n) (m : ℕ) (packed : Tensor (OffsetEnclosure.Data c m))
    (B : ReductionEntries (OffsetEnclosure.count c)) : Prop :=
  let b := baseData c m packed
  profile c b = B.profile ∧
  InstantiationCandidate.decodePressure c (ReductionCandidate.core c b) = B.pressure ∧
  adjoints c b = B.adjointFields ∧
  linkedOffset c b (withPackedOffset c m packed B.offset) = B.offset

open OffsetEnclosure in
private theorem offset_from_candidate (s : ReductionAdjoint.Layout n) (m : ℕ)
    (w : (ReductionOffset.checkedPrograms s m).witness)
    (d : CellLayerData (ReductionOffset.count s) C nE nM) (B : ReductionEntries (ReductionOffset.count s))
    (agree : Agrees) (symmetries : ProfileSymmetries)
    (installed : OffsetInstalled d B)
    (inst : InstantiationBounded d B.profile B.pressure B.adjointFields) :
    let c := s.base.base
    let packed := extensionData c m (ReductionOffset.reductionView s) w.val
    LayerFields c d (baseData c m packed) → EntryFields c m packed B →
    IsOffsetExpansionEntry d B.profile B.pressure B.adjointFields B.offset := by
  intro c packed layer entries
  obtain ⟨active, frame, domain, actuator⟩ := layer
  obtain ⟨vel, pressure, adjoint, offset⟩ := entries
  have sound := ReductionOffset.offsetExpansion_of_checkedPrograms s m w d B.offset agree symmetries
    active frame domain actuator
  exact offset_of_entryFields d B _ _ _ _ vel pressure adjoint offset installed inst sound

private theorem packedLayerFields (s : Reduction.Layout n width c e m) (a : Sources s P)
    (shells : ℕ) (view : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])
    (w : Tensor P) (reps : Finset (ℤ × ℤ)) (raw : Tensor (ReductionOffset.Data s.base shells))
    (same : raw = read (entriesLayout s a shells view).reduction w) :
    let c₀ := s.base.base.base
    let packed := OffsetEnclosure.extensionData c₀ shells (ReductionOffset.reductionView s.base) raw
    LayerFields c₀ (decodePacked s a shells view w reps) (OffsetEnclosure.baseData c₀ shells packed) := by
  intro c₀ packed
  let d := decodePacked s a shells view w reps
  let B := entries s a shells view w
  let u := a.data w
  let seed := decodedData s a w reps B.offset
  let cells := mesh_count s a w reps B.offset
  let base := Reduction.root s u
  have hbase : OffsetEnclosure.baseData c₀ shells packed = ReductionAdjoint.reductionData s.base base :=
    (ReductionOffset.coefficientBase_eq s.base shells raw).trans
      (congrArg (ReductionAdjoint.reductionData s.base)
        ((congrArg (ReductionOffset.baseData s.base shells) same).trans (entries_prefix s a shells view w)))
  have fields : LayerFields c₀ d (ReductionAdjoint.reductionData s.base base) :=
    ReductionOffset.decodedFields s.base base reps (Reduction.ambient s u seed cells) cells B
  exact Eq.mp (congrArg (LayerFields c₀ d) hbase.symm) fields

private theorem packedOffsetInstalled (s : Reduction.Layout n width c e m) (a : Sources s P)
    (shells : ℕ) (view : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])
    (w : Tensor P) (reps : Finset (ℤ × ℤ)) :
    let d := decodePacked s a shells view w reps
    let B := entries s a shells view w
    OffsetInstalled d B := by
  intro d B
  let u := a.data w
  let seed := decodedData s a w reps B.offset
  let cells := mesh_count s a w reps B.offset
  let base := Reduction.root s u
  let ambient := Reduction.ambient s u seed cells
  let d₀ := ReductionAdjoint.decodedData s.base base reps ambient cells B
  exact offsetInstalled_of_eq d₀ d (ReductionAdjoint.reduction s.base base B) B rfl
    (entries_retained s a shells view w)
    (ReductionOffset.decodedData_offset s.base base reps ambient cells B)

open OffsetEnclosure in
private theorem packedEntryFields (s : Reduction.Layout n width c e m) (a : Sources s P)
    (shells : ℕ) (view : TensorMap [P] [Vec (blockWidth (parameters s) shells)])
    (w : Tensor P) (raw : Tensor (ReductionOffset.Data s.base shells))
    (same : raw = read (entriesLayout s a shells view).reduction w) :
    let c₀ := s.base.base.base
    EntryFields c₀ shells (extensionData c₀ shells (ReductionOffset.reductionView s.base) raw)
      (entries s a shells view w) :=
  ReductionEntriesPacked.offsetFields_of_read (entriesLayout s a shells view) w raw same

set_option maxHeartbeats 600000 in
/-- The offset checks refer to the same offset, pressure, profile, and adjoint
entries as the earlier native reduction checks. -/
theorem offsetExpansion_of_witness (s : Reduction.Layout n width c e m) (a : Sources s P)
    (shells : ℕ) (view : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])
    (w : Tensor P) (reps : Finset (ℤ × ℤ))
    (checked : (ReductionOffset.checkedPrograms s.base shells).witness)
    (same : checked.val = read (entriesLayout s a shells view).reduction w)
    (agree : OffsetEnclosure.Agrees) (symmetries : OffsetEnclosure.ProfileSymmetries)
    (inst : let d := decodePacked s a shells view w reps
      let B := entries s a shells view w
      InstantiationBounded d B.profile B.pressure B.adjointFields) :
    let d := decodePacked s a shells view w reps
    let B := entries s a shells view w
    IsOffsetExpansionEntry d B.profile B.pressure B.adjointFields B.offset := by
  intro d B
  exact offset_from_candidate s.base shells checked d B agree symmetries
    (packedOffsetInstalled s a shells view w reps) inst
    (packedLayerFields s a shells view w reps checked.val same)
    (packedEntryFields s a shells view w checked.val same)

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
