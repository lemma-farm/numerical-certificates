import Certificate.PairSurrogateNative
import Translation.InstanceDataReductionNativeData
import Translation.PairSurrogateRecord

namespace AlpogeBuckmaster.Translation.PairSurrogate.Native

open NumericalCertificates RealNode CellCalculusRecord
open Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.CellReduction.Instantiation
noncomputable section

private def coversBothSigns (source catalog : Finset (ℤ × ℤ)) : Prop :=
  source ⊆ catalog ∧ source.image Neg.neg ⊆ catalog

private abbrev actuatorLabels (r : InstanceData.Reduction.Layout n width c e m) := (InstanceData.Reduction.modes r).actuators

private abbrev pinLabels (r : InstanceData.Reduction.Layout n width c e m) :=
  fun (i : Fin (InstanceData.Reduction.parameters r)) => ((LinkedPotentials.potentialLayout r.base.base).pinCells i).labels

/-- Both signs of each installed actuator and pin label occur in the cell
pairing catalog. This condition depends only on the finite layout. -/
def ReductionSupport (r : InstanceData.Reduction.Layout n width c e m)
    (v : InstanceData.Reduction.Native.Sources r P) : Prop :=
  (∀ i, coversBothSigns (actuatorLabels r i) v.cells.pairLabels) ∧
  (∀ i K, coversBothSigns (pinLabels r i K) v.cells.pairLabels)

instance (r : InstanceData.Reduction.Layout n width c e m) (v : InstanceData.Reduction.Native.Sources r P) :
    Decidable (ReductionSupport r v) := by
  unfold ReductionSupport coversBothSigns
  infer_instance

def reductionSupportRow (r : InstanceData.Reduction.Layout n width c e m)
    (v : InstanceData.Reduction.Native.Sources r P) : Region P Tests :=
  ⟨[[]], tensorMap [_w,_u,_v,_q,_ε] =>
    letTensor ok : R0 := ∑ᵀ over [] => if ReductionSupport r v then 1 else 0;
    yieldTensors [ok]⟩

theorem reductionSupport_of_pass (r : InstanceData.Reduction.Layout n width c e m)
    (v : InstanceData.Reduction.Native.Sources r P) (w : Tensor P) (xs : Tuple Tensor Tests)
    (pass : (reductionSupportRow r v).Mem w xs) : ReductionSupport r v := by
  have pos := pass.1 (fun j => j.elim0)
  let check : Step (P :: Tests) R0 := ∑ᵀ over [] => if ReductionSupport r v then 1 else 0
  change 0 < check.eval (.cons w xs) (fun j => j.elim0) at pos
  by_contra missing
  simp only [check, ite_eq_right missing] at pos
  exact (lt_irrefl (0 : ℝ)) pos

private theorem signed_mem {S T : Finset (ℤ × ℤ)} {ι : ℤ × ℤ}
    (cover : coversBothSigns S T) (hi : ι ∈ S) : ι ∈ T ∧ -ι ∈ T :=
  ⟨cover.1 hi, cover.2 (Finset.mem_image_of_mem Neg.neg hi)⟩

set_option maxHeartbeats 1400000 in
/-- The checked static catalogs are exactly the supports read by the paper
pin and actuator records on the decoded reduction. -/
theorem supportChecks_on_reduction (r : InstanceData.Reduction.Layout n width c e m)
    (v : InstanceData.Reduction.Native.Sources r P) (w : Tensor P)
    (reps : Finset (ℤ × ℤ)) (O : OffsetExpansionEntry (InstanceData.Reduction.parameters r))
    (same : v.cells.toLayout.mesh w = (InstanceData.Reduction.Native.decodedData r v w reps O).mesh)
    (passes : ReductionSupport r v) :
    let D := InstanceData.Reduction.Native.decodedData r v w reps O
    SupportChecks (D := v.cells.withCharges w D same)
      (InstanceData.Reduction.paperInstance r (v.data w)).actuatorModes
      (v.cells.decodeWithPins w D same) := by
  intro D
  have labels : (v.cells.decodeWithPins w D same).pairLabels = v.cells.pairLabels :=
    (v.cells.decodeWithPins_matches w D same).2.labels.symm
  constructor
  · intro i ι hi
    change ι ∈ actuatorLabels r i at hi
    rw [labels]
    exact signed_mem (passes.1 i) hi
  · intro i K ι hi
    change ι ∈ pinLabels r i K at hi
    rw [labels]
    exact signed_mem (passes.2 i K) hi

end
end AlpogeBuckmaster.Translation.PairSurrogate.Native
