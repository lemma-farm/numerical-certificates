import UpstreamOffsetCheck
import Translation.InstanceDataReductionNativeInputs

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.CellReduction.Instantiation
open InstanceData.Reduction (Layout parameters)
open WeightEnclosure.Cumulative (EnclosureChecks)
noncomputable section

set_option maxHeartbeats 1200000 in
/-- The cumulative conclusions on the projection of *all seven* paper
records. The same tensor supplies the closed-pin record, tree and assembly. -/
theorem native_inputs_offset
    (s : Layout n width c e m) (extra : ℕ) (a : Programs (Data s extra) n (parameters s))
    (src : InstanceData.Reduction.Native.Sources s (Data s extra))
    (v : InstanceData.Reduction.Native.InputLayout s (nativeSources s extra src))
    (secants : SecantTable s.weights.bounds.labels)
    (w : (withOffset s extra a v.reps secants src v.shells v.offset).witness) :
      let I := v.inputs s (nativeSources s extra src) w.val
      EnclosureChecks I.D I.X I.N I.B ∧ a.Checked w.val ∧
        IsOffsetExpansionEntry I.D I.B.profile I.B.pressure I.B.adjointFields I.B.offset := by
  have h := native_offset_checked s extra a v.reps secants src v.shells v.offset v.globalError w
  let src' := nativeSources s extra src
  let I := v.inputs s src' w.val
  exact Eq.mp (congrArg (fun d => EnclosureChecks d I.X I.N I.B ∧ a.Checked w.val ∧
    IsOffsetExpansionEntry d I.B.profile I.B.pressure I.B.adjointFields I.B.offset) (v.layer_eq s src' w.val).symm) h

/-- info: 'AlpogeBuckmaster.Translation.CellReduction.native_inputs_offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_inputs_offset

attribute [local irreducible] withOffset Region.Mem InstanceData.Reduction.Native.InputLayout.inputs

set_option maxHeartbeats 1200000 in
/-- The cumulative conclusions on the projection of *all seven* paper
records. The same tensor supplies the closed-pin record, tree and assembly. -/
theorem exists_checked_inputs_offset
    (s : Layout n width c e m) (extra : ℕ) (a : Programs (Data s extra) n (parameters s))
    (src : InstanceData.Reduction.Native.Sources s (Data s extra))
    (v : InstanceData.Reduction.Native.InputLayout s (nativeSources s extra src))
    (secants : SecantTable s.weights.bounds.labels)
    (valid : (withOffset s extra a v.reps secants src v.shells v.offset).Valid) :
    ∃ w : Tensor (Data s extra),
      let I := v.inputs s (nativeSources s extra src) w
      EnclosureChecks I.D I.X I.N I.B ∧ a.Checked w ∧
        IsOffsetExpansionEntry I.D I.B.profile I.B.pressure I.B.adjointFields I.B.offset := by
  obtain ⟨w, passes⟩ := valid
  let checked : (withOffset s extra a v.reps secants src v.shells v.offset).witness := ⟨w, passes⟩
  have sound := native_inputs_offset s extra a src v secants checked
  exact ⟨w, sound⟩

/-- info: 'AlpogeBuckmaster.Translation.CellReduction.exists_checked_inputs_offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_checked_inputs_offset

end
end AlpogeBuckmaster.Translation.CellReduction
