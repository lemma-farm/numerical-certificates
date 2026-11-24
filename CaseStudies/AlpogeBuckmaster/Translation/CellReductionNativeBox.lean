import Translation.CellReductionNativeEnclosure
import Translation.InstanceDataReductionNativeInputs
import Translation.InstanceDataReductionSecantCertificate

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open InstanceData.Reduction (Layout parameters)
open InstanceData.Reduction.Native (InputLayout Sources)
open WeightEnclosure.Cumulative (sharedPrograms enclosureWitnessOfSecants boxUniform_boundValues)
noncomputable section

/-- The enclosure branch certifies the common box and the bound values entry
for the layer actually used by the tree, cell calculus and assembly. -/
theorem native_inputs_box (s : Layout n width c e m) (extra : ℕ)
    (a : Programs (Data s extra) n (parameters s)) (src : Sources s (Data s extra))
    (v : InputLayout s (nativeSources s extra src)) (k : SecantTable s.weights.bounds.labels)
    (w : (withEnclosure s extra a v.reps k).witness) :
    let I := v.inputs s (nativeSources s extra src) w.val
    IsBoxUniform I.D ∧ ∃ F : GivenShape.BoundValuesEntry I.D, GivenShape.IsBoundValuesEntry I.D F := by
  let source := nativeSources s extra src
  let B := InstanceData.Reduction.Native.entries s source v.shells v.offset w.val
  let seed := InstanceData.Reduction.Native.decodedData s source w.val v.reps B.offset
  let u := enclosureWitnessOfSecants s (sharedPrograms s) v.reps k.layout (enclosureOfCells s extra a v.reps k w)
  dsimp only
  rw [v.layer_eq s source w.val]
  exact boxUniform_boundValues s (sharedPrograms s) v.reps u seed
    (InstanceData.Reduction.Native.mesh_count s source w.val v.reps B.offset) B

end
end AlpogeBuckmaster.Translation.CellReduction
