import UpstreamEnclosureInstanceCheck
import Translation.CellReductionNativeEnclosure
import Translation.InstanceDataReductionNativeInputs

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open InstanceData.Reduction (Layout parameters)
open WeightEnclosure.Cumulative (EnclosureChecks)
noncomputable section

attribute [local irreducible] withEnclosure InstanceData.Reduction.instanceData
  InstanceData.Reduction.Native.entries InstanceData.Reduction.Native.decodePacked ReductionNumbers.decode

set_option maxHeartbeats 1200000 in
/-- One finite cell/instance/enclosure certificate supplies the four native
records, ten outer clauses and the checks on the same cell payload. -/
theorem exists_native_enclosure_checked
    (s : Layout n width c e m) (extra : ℕ) (a : Programs (Data s extra) n (parameters s))
    (reps : Finset (ℤ × ℤ)) (k : SecantTable s.weights.bounds.labels)
    (src : InstanceData.Reduction.Native.Sources s (Data s extra)) (shells : ℕ)
    (offset : TensorMap [Data s extra] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])
    (globalError : TensorMap [Data s extra] [R0])
    (valid : (withEnclosure s extra a reps k).Valid) :
    ∃ w : Tensor (Data s extra),
      let source := nativeSources s extra src
      let u := source.data w
      let b := InstanceData.Reduction.Native.entries s source shells offset w
      let d := InstanceData.Reduction.Native.decodePacked s source shells offset w reps
      let N := ReductionNumbers.decode s.base (InstanceData.Reduction.root s u) globalError w
      EnclosureChecks d (InstanceData.Reduction.instanceData s u) N b ∧ a.Checked w := by
  obtain ⟨v,h⟩ := valid
  let w : (withEnclosure s extra a reps k).witness := ⟨v,h⟩
  have checked := native_enclosure_of_witness s extra a reps k w src shells offset globalError
    (WeightEnclosure.Cumulative.enclosureChecks_checked s reps k.layout (enclosureOfCells s extra a reps k w))
  exact ⟨v, checked⟩

/-- info: 'AlpogeBuckmaster.Translation.CellReduction.exists_native_enclosure_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_native_enclosure_checked

set_option maxHeartbeats 1200000 in
/-- The enclosure and earlier checks on the single dependent tuple whose
tree, closed-pin calculus and layer entries are also read from this tensor. -/
theorem native_inputs_enclosure
    (s : Layout n width c e m) (extra : ℕ) (a : Programs (Data s extra) n (parameters s))
    (src : InstanceData.Reduction.Native.Sources s (Data s extra))
    (v : InstanceData.Reduction.Native.InputLayout s (nativeSources s extra src))
    (k : SecantTable s.weights.bounds.labels)
    (w : (withEnclosure s extra a v.reps k).witness) :
    let I := v.inputs s (nativeSources s extra src) w.val
    EnclosureChecks I.D I.X I.N I.B ∧ a.Checked w.val := by
  have h := native_enclosure_of_witness s extra a v.reps k w src v.shells v.offset v.globalError
    (WeightEnclosure.Cumulative.enclosureChecks_checked s v.reps k.layout (enclosureOfCells s extra a v.reps k w))
  let src' := nativeSources s extra src
  let I := v.inputs s src' w.val
  exact Eq.mp (congrArg (fun d => EnclosureChecks d I.X I.N I.B ∧ a.Checked w.val)
    (v.layer_eq s src' w.val).symm) h

/-- info: 'AlpogeBuckmaster.Translation.CellReduction.native_inputs_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_inputs_enclosure

theorem exists_native_inputs_enclosure
    (s : Layout n width c e m) (extra : ℕ) (a : Programs (Data s extra) n (parameters s))
    (src : InstanceData.Reduction.Native.Sources s (Data s extra))
    (v : InstanceData.Reduction.Native.InputLayout s (nativeSources s extra src))
    (k : SecantTable s.weights.bounds.labels)
    (valid : (withEnclosure s extra a v.reps k).Valid) :
    ∃ w : Tensor (Data s extra),
      let I := v.inputs s (nativeSources s extra src) w
      EnclosureChecks I.D I.X I.N I.B ∧ a.Checked w := by
  obtain ⟨data, pass⟩ := valid
  let w : (withEnclosure s extra a v.reps k).witness := ⟨data, pass⟩
  have checked := native_inputs_enclosure s extra a src v k w
  exact ⟨data, checked⟩

/-- info: 'AlpogeBuckmaster.Translation.CellReduction.exists_native_inputs_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_native_inputs_enclosure

end
end AlpogeBuckmaster.Translation.CellReduction
