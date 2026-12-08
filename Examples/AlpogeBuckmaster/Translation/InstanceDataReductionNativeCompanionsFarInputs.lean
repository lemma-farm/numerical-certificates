import Translation.InstanceDataReductionNativeCompanionsFarProgram
import Auxiliary.InstanceDataWeightMirror
import Translation.InstanceDataReductionNativeInputs
import Translation.InstanceDataReductionSecants
import Translation.ReferenceFarFieldMembers

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell GivenShape Assembly
open private referenceInput_eval from Translation.InstanceDataReductionSecants
noncomputable section

attribute [local irreducible] Region.Mem Reduction.certificate

variable (s : Reduction.Layout n width c e m) (a : Sources s P) (f : FarFieldView s a)
  (w : (withFarFieldChecks s a f).witness)

private def exteriorChecks :=
  CellReduction.join a.exteriorData (CellReduction.identityView P)
    (FarField.certificate a.exterior) (f.alignment s a)

private def exteriorWitness : (exteriorChecks s a f).witness :=
  CellReduction.lastWitness (CellReduction.identityView P) (CellReduction.identityView P)
    (withChargeChecks s a) (exteriorChecks s a f) w

private def referenceWitness : (ReferenceInstantiation.certificate s.base.base.base).witness :=
  Reduction.secantReferenceWitness s
    ⟨a.data w.val, reductionPass_of_chargeWitness s a (beforeFarFieldChecks s a f w)⟩

private theorem referenceWitness_val :
    (referenceWitness s a f w).val =
      ReductionView.referenceData s.base s.model (a.data w.val) := rfl

private theorem alignment_pass (ε : ℝ) (hε : 0 < ε) :
    (f.alignment s a).conclusion.Mem w.val (WeightEnclosure.slack ε) := by
  let compared := CellReduction.lastWitness a.exteriorData (CellReduction.identityView P)
    (FarField.certificate a.exterior) (f.alignment s a) (exteriorWitness s a f w)
  apply compared.property
  unfold Region.Mem
  exact ⟨fun _ => hε,trivial⟩

attribute [local irreducible] TensorMap.eval ReductionView.referenceData in
private theorem reference_proj :
    f.reference.eval (.cons (PotentialEntry.read a.exteriorData w.val) .nil) =
      .cons (referenceWitness s a f w).val .nil := by
  have equal := InstanceDataWeightMirror.equality_of_check
    (a.exteriorData.pipeMaps f.reference) (a.reduction.pipeMaps (Reduction.secantReferenceInput s))
    w.val (alignment_pass s a f w)
  rw [TensorMap.pipeMaps_eval,TensorMap.pipeMaps_eval,CellCalculusRecord.projection_tuple a.exteriorData w.val,
    CellCalculusRecord.projection_tuple a.reduction w.val,referenceInput_eval] at equal
  rw [FarField.singleton_eq (f.reference.eval _),referenceWitness_val]
  exact congrArg (fun u => Tuple.cons u .nil) equal

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
