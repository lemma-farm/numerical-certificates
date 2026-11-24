import Translation.AssemblyPotentialNativeCoverProgram
import Translation.AssemblyPotentialNativeCoverProjection
import Translation.AssemblyGammaNativeProjection
import Translation.TreeCandidateRecord

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Assembly AssemblyPotential AssemblyPotential.Packed
open AssemblyCellBlocks AssemblyCellBlocks.Packed
open CellCalculus CellCalculusRecord
open TreeCandidate.Packed (creditIndex creditPatchWithPins_at)
open AssemblyGamma (resolved_at_native band_at_native)
open AssemblyGamma.NativeCertificate (tested_of_witness)
open private potentialCoverRegions from Translation.AssemblyPotentialNativeCoverProgram
open private memberMargin from Translation.AssemblyRowFunctionalBudgets
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600
variable {n width c e m : ℕ} {P : TensorTy}

theorem potentialReferenceLabels_at
    (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a) (w : Tensor P) :
    (v.inputs s a w).D.givenLabels = staticPotentialReferenceLabels s := by
  change ShapeValues.referenceHarmonics (rowLayout s).rowShift.shift _ = _
  simp only [ShapeValues.referenceHarmonics, staticPotentialReferenceLabels,
    InstanceData.fieldModes, harmonicsOf, GivenJetData.model, closureData, ProfileField.givenJets_keys,
    Finset.image_image]
  rfl

private def packedCreditLabels {shift : RowShift.Layout n} (l : FiniteLayout P shift k)
    (credit : Fin l.patchCount → ℤ × ℤ) (w : Tensor P) (raw : CellLayerData k C e m)
    (same : l.toLayout.mesh w = raw.mesh) :
    Fin (l.decodeWithPins w raw same).creditCount → ℤ × ℤ :=
  fun j => credit (creditIndex l w raw same j)

private theorem packedCreditPatchLabel {shift : RowShift.Layout n} (l : FiniteLayout P shift k)
    (w : Tensor P) (raw : CellLayerData k C e m) (same : l.toLayout.mesh w = raw.mesh)
    (j : Fin (l.decodeWithPins w raw same).creditCount) :
    ((l.decodeWithPins w raw same).creditPatch j).label = (l.patch (creditIndex l w raw same j)).label := by
  rw [creditPatchWithPins_at]; rfl

private theorem packedCreditKey {shift : RowShift.Layout n} (l : FiniteLayout P shift k)
    (credit : Fin l.patchCount → ℤ × ℤ) (w : Tensor P) (raw : CellLayerData k C e m)
    (same : l.toLayout.mesh w = raw.mesh) (order : ℕ)
    (key : ∀ j, labelHarmonic order (credit j) = flipLabel (l.patch j).label ∧ (l.patch j).label ≠ 0)
    (j : Fin (l.decodeWithPins w raw same).creditCount) :
    labelHarmonic order (packedCreditLabels l credit w raw same j) =
      flipLabel ((l.decodeWithPins w raw same).creditPatch j).label ∧
      ((l.decodeWithPins w raw same).creditPatch j).label ≠ 0 := by
  simpa only [packedCreditLabels, packedCreditPatchLabel] using key (creditIndex l w raw same j)

private theorem packedCreditCut {shift : RowShift.Layout n} (l : FiniteLayout P shift k)
    (w : Tensor P) (raw : CellLayerData k C e m) (same : l.toLayout.mesh w = raw.mesh)
    (order : ℕ) {support : Finset (ℤ × ℤ)}
    (cut : ∀ (j : Fin l.patchCount) (ι : support),
      labelHarmonic order ι.val ≠ flipLabel (l.patch j).label ∧
        labelHarmonic order ι.val ≠ -flipLabel (l.patch j).label)
    (j : Fin (l.decodeWithPins w raw same).creditCount) (ι : support) :
    labelHarmonic order ι.val ≠ flipLabel ((l.decodeWithPins w raw same).creditPatch j).label ∧
      labelHarmonic order ι.val ≠ -flipLabel ((l.decodeWithPins w raw same).creditPatch j).label := by
  simpa only [packedCreditPatchLabel] using cut (creditIndex l w raw same j) ι

section
variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
local notation "L" => a.cells.forReduction s a.reduction
private theorem potentialLabelCertificate_sound (credit : Fin (L).patchCount → ℤ × ℤ)
    (w : (potentialCoverCertificate s a v credit).witness) :
    CoverLabelChecks L v.assembly s.model
      (staticPotentialReferenceLabels s) ProfileKey.azimuthOrder credit := by
  let r := coverLabelRegion L v.assembly s.model
    (staticPotentialReferenceLabels s) ProfileKey.azimuthOrder credit
  exact coverLabelRegion_sound _ _ _ _ _ _ w.val
    (tested_of_witness _ w (show r ∈ potentialCoverRegions s a v credit from List.mem_cons_self))

/-- The paper credit index reads the same fixed lattice label. -/
def potentialCreditLabels (credit : Fin (L).patchCount → ℤ × ℤ) (w : Tensor P) :
    Fin (v.inputs s a w).R.creditCount → ℤ × ℤ := by
  dsimp only [InputLayout.inputs]
  exact packedCreditLabels L credit w
    (replayData s a w v.reps (entries s a v.shells v.offset w))
    (cellMesh s a w v.reps (entries s a v.shells v.offset w))

local notation "d" w => replayData s a w v.reps (entries s a v.shells v.offset w)
local notation "same" w => cellMesh s a w v.reps (entries s a v.shells v.offset w)
local notation "I" w => v.inputs s a w
local notation "D₀" w => (L).withCharges w (d w) (same w)
local notation "R₀" w => (L).decodeWithPins w (d w) (same w)
local notation "A₀" w =>
  decodeAssembly (v.cellPlan.axes L w (d w) (same w)) (v.assembly.blockTables L w (d w) (same w))
    (AssemblyRows.cellActuatorModel (D₀ w))
local notation "Q₀" w => AssemblyCouplingPacked.decode (v.assembly.couplingLayout L w (d w) (same w)) w

private theorem strict_member {T : Type} [Fintype T] {p : T → Prop}
    (h : ∀ i, p i) : AssemblyRows.StrictMargins (fun i => memberMargin (p i)) := by
  refine ⟨fun o => ?_,trivial⟩
  change 0 < memberMargin (p ((Fintype.equivFin T).symm (o 0)))
  simp [memberMargin,h]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2300000 in
/-- All cover checks refer to the assembly and credit coordinates in the native inputs. -/
theorem potentialCover_of_pass (credit : Fin (L).patchCount → ℤ × ℤ) (w : Tensor P)
    (passed : IncludedAt w (potentialCoverCertificate s a v credit).premise
      (potentialCoverCertificate s a v credit).conclusion) :
    CoverChecks (D := (I w).D) (R := (I w).R) (I w).Y.assembly (I w).Y.coupling
      (potentialCreditLabels s a v credit w) := by
  dsimp only [InputLayout.inputs, CoverViews.rawEntries]
  change CoverChecks (D := (D₀ w)) (R := (R₀ w)) (A₀ w) (Q₀ w) (packedCreditLabels L credit w (d w) (same w))
  let witness : (potentialCoverCertificate s a v credit).witness := ⟨w,passed⟩
  obtain ⟨leak,partners,link,labels,unique,given,complete,model,key,cut⟩ :=
    potentialLabelCertificate_sound s a v credit witness
  let J (K : Fin ((d w)).mesh.count) : Fin n := K.cast (congrArg CellMesh.count (same w)).symm
  have hr (K : Fin ((d w)).mesh.count) : ((D₀ w)).mesh.resolved K = ((rowLayout s).rowShift.mesh.cells (J K)).resolved :=
    resolved_at_native L w (d w) (same w) K
  have hb (K : Fin ((d w)).mesh.count) : ((D₀ w)).mesh.band K = ((rowLayout s).rowShift.mesh.cells (J K)).band :=
    band_at_native L w (d w) (same w) K
  have hl (K : Fin ((d w)).mesh.count) : (((A₀ w)).blocks K).leakModes = coverLeakModes L v.assembly (J K) :=
    coverLeakModes_at L v.assembly w (d w) (same w) K (AssemblyRows.cellActuatorModel ((D₀ w)))
  have hm (K : Fin ((d w)).mesh.count) : modelSupport ((D₀ w)) K = coverModelSupport s.model (J K) := rfl
  have hh (K : Fin ((d w)).mesh.count) : (((Q₀ w)).potential K).harmonicLabels = coverHarmonics L v.assembly (J K) :=
    coverHarmonics_at L v.assembly w (d w) (same w) K
  have hg (K : Fin ((d w)).mesh.count) (i : Fin (((Q₀ w)).potential K).groupCount) :
      (((Q₀ w)).potential K).groupHarmonics i = coverGroupHarmonics L v.assembly (J K) i := rfl
  have hp (K : Fin ((d w)).mesh.count) (i : Fin (((Q₀ w)).potential K).groupCount) :
      (((Q₀ w)).potential K).groupPartners i = coverGroupPartners L v.assembly (J K) i :=
    coverGroupPartners_at L v.assembly w (d w) (same w) K i
  have hmode (K : Fin ((d w)).mesh.count) (i : Fin (((Q₀ w)).potential K).groupCount) :
      (((Q₀ w)).potential K).groupModes i = coverGroupModes L v.assembly (J K) i := rfl
  have ho : ((D₀ w)).azimuthOrder = ProfileKey.azimuthOrder := rfl
  have hgiven : ((D₀ w)).givenLabels = staticPotentialReferenceLabels s := by
    simpa only [InputLayout.inputs] using potentialReferenceLabels_at s a v w
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro K
    apply strict_member
    intro i
    rw [hr K,hb K]
    exact leak (J K) ⟨i.val,hl K ▸ i.property⟩
  · intro K i
    apply strict_member
    intro ι
    rw [hr K,hb K]
    exact partners (J K) i ⟨ι.val,hp K i ▸ ι.property⟩
  · intro K
    apply strict_member
    rintro ⟨ι,α⟩
    simp only
    obtain h | h | ⟨i, h₁,h₂,h₃⟩ :=
      link (J K) ⟨ι.val,hr K ▸ ι.property⟩ ⟨α.val,hm K ▸ α.property⟩
    · exact Or.inl (Eq.mp (congrArg (ι.val - α.val ∈ ·) (hr K).symm) h)
    · exact Or.inr (Or.inl (Eq.mp (congrArg (ι.val - α.val ∈ ·) (hb K).symm) h))
    · exact Or.inr (Or.inr ⟨i, Eq.mp (congrArg (ι.val ∈ ·) (hmode K i).symm) h₁,
        Eq.mp (congrArg (ι.val - α.val ∈ ·) (hp K i).symm) h₂,
        Eq.mp (congrArg (-α.val ∈ ·) (hg K i).symm) h₃⟩)
  · intro K i
    apply strict_member
    intro β
    rw [hh K]
    exact labels (J K) i ⟨β.val,hg K i ▸ β.property⟩
  · intro K i j
    apply strict_member
    intro β
    rw [hg K j]
    exact unique (J K) i j ⟨β.val,hg K i ▸ β.property⟩
  · intro K
    apply strict_member
    intro α
    rw [ho,hgiven]
    exact given (J K) ⟨α.val,hh K ▸ α.property⟩
  · intro K
    apply strict_member
    intro β
    rw [ho,hh K]
    exact complete (J K) ⟨β.val,hgiven ▸ β.property⟩
  · intro K
    apply strict_member
    intro α
    rw [hh K]
    exact model (J K) ⟨α.val,hm K ▸ α.property⟩
  · apply strict_member
    intro j
    rw [ho]
    exact packedCreditKey L credit w (d w) (same w) ProfileKey.azimuthOrder key j
  · intro K j
    apply strict_member
    intro ι
    rw [ho]
    have h : ι.val ∈ ((rowLayout s).rowShift.mesh.cells (J K)).resolved ∪
        ((rowLayout s).rowShift.mesh.cells (J K)).band :=
      Eq.mp (congrArg (ι.val ∈ ·) (congrArg₂ (· ∪ ·) (hr K) (hb K))) ι.property
    exact packedCreditCut L w (d w) (same w) ProfileKey.azimuthOrder (cut (J K)) j ⟨ι.val,h⟩
  · intro K
    exact coverProjection_sound L v.assembly w (d w) (same w) K
      (tested_of_witness _ witness (List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨J K,List.mem_finRange _,rfl⟩)))

/-- info: 'AlpogeBuckmaster.Translation.InstanceData.Reduction.Native.potentialCover_of_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms potentialCover_of_pass

end
end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
