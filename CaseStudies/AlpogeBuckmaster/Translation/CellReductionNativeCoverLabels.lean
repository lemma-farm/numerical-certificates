import Certificate.CellReductionCoverLabels
import Translation.ModeCoverWeightLabels
import Translation.InstanceDataReductionNativeData

namespace AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative

open NumericalCertificates Breakdown Breakdown.CertCell GivenShape
open Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation InstanceData
noncomputable section

private theorem native_catalog (s : Reduction.Layout n width c e m)
    (u : Tensor (Reduction.Data s)) (reps : Finset Label) :
    ShapeValues.harmonics (Reduction.rowLayout s).rowShift.shift
      (LinkedInstantiation.freqTable s.base.base.base (Reduction.Native.core s u)) reps =
      harmonicCatalog s reps := by
  unfold harmonicCatalog ShapeValues.harmonics ShapeValues.referenceHarmonics
  let t := (Reduction.rowLayout s).rowShift.shift
  let data := ShiftEnclosure.referenceData t
    (ShapeValues.shiftData t (LinkedInstantiation.freqTable s.base.base.base (Reduction.Native.core s u)))
  let field := (ProfileField.givenJets (ShiftEnclosure.refC t) t.refMembers data).model
  have harmonic : harmonicsOf ProfileKey.azimuthOrder field =
      (fieldModes t.refMembers).image (labelHarmonic ProfileKey.azimuthOrder) := by
    rw [← fieldModes_eq (ShiftEnclosure.refC t) t.refMembers data]
    simp only [harmonicsOf, labelsOf, Finset.image_image]
    rfl
  rw [harmonic]; rfl

/-- Install the label facts for the native decoded data shared by the cover
and assembly checks. Only the static comparisons in the label row are used. -/
theorem labelLinks_of_native (s : Reduction.Layout n width c e m)
    (a : Reduction.Native.Sources s P) (w : Tensor P) (reps : Finset Label)
    (O : OffsetExpansionEntry (Parameters s)) (cover : ModeCoverLabels.Layout e m)
    (ts : Tuple Tensor T) (pass : (labelCheck s reps cover).Mem w ts) :
    ModeCover.LabelLinks (Reduction.Native.decodedData s a w reps O) cover
      (LabelAlignment.classes s.weights.weights cover) := by
  have h := LabelAlignment.valid_of_mem _ _ _ _ w ts pass
  refine ⟨h.1, h.2.1, fun _ _ => LabelAlignment.classOf_eq_classes _ _ _ _ h,
    fun _ _ β => congrArg (fun v : Finset Label => (v : Set Label)) (h.2.2.1 β),
    fun _ _ β => congrArg (fun v : Finset Label => (v : Set Label)) (h.2.2.2.1 β), ?_⟩
  intro q hq
  change ShapeValues.harmonics (Reduction.rowLayout s).rowShift.shift
    (LinkedInstantiation.freqTable s.base.base.base (Reduction.Native.core s (a.data w))) reps ⊆ cover.harmonics
  rw [native_catalog]
  exact h.2.2.2.2.1

end
end AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
