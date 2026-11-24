import Translation.PairSurrogateReplay
import Translation.PairSurrogateReplaySupport
import Translation.PairSurrogateModal

namespace AlpogeBuckmaster.Translation.PairSurrogate.Native

open NumericalCertificates RealNode CellCalculusRecord
open Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellLayerSystem
open Breakdown.CellReduction.Instantiation Breakdown.CertReduction FourierReference
noncomputable section

set_option maxHeartbeats 1400000 in
/-- The same compact fields and coverage row apply to the final native
record, whose cell views are aligned with the replayed mesh. -/
theorem supportedBudget_on_replay (r : ReductionLayout n width c e m)
    (v : InstanceData.Reduction.Native.Sources r P) (a : PackedLayout (v.cells.forReduction r v.reduction))
    (w : (reductionCertificate r v a).witness)
    (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (InstanceData.Reduction.parameters r))
    (same : (v.cells.forReduction r v.reduction).toLayout.mesh w.val =
      (InstanceData.Reduction.Native.replayData r v w.val reps B).mesh)
    (modes : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (u : (ProfileField.certificate c rs).witness),
        ExactModes (ProfileField.shapeParams c rs u.val) (ProfileField.givenJets c rs u.val).model)
    (regular : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (u : (ProfileField.certificate c rs).witness),
        DifferentiableKeys (ProfileField.shapeParams c rs u.val) (ProfileField.givenJets c rs u.val).model)
    (symmetry : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (u : (ProfileField.certificate c rs).witness),
        let Q := ProfileField.shapeParams c rs u.val
        let D := (ProfileField.givenJets c rs u.val).model
        ConjugateKeys Q D ∧ FlipKeys Q D)
    (pin : Instance.IsPinInstance
      ((v.cells.forReduction r v.reduction).withCharges w.val
        (InstanceData.Reduction.Native.replayData r v w.val reps B) same))
    (cell : CellCalculus.CellCalculusConditions
      ((v.cells.forReduction r v.reduction).withCharges w.val
        (InstanceData.Reduction.Native.replayData r v w.val reps B) same)
      ((v.cells.forReduction r v.reduction).decode w.val
        (InstanceData.Reduction.Native.replayData r v w.val reps B) same)) :
    let l := v.cells.forReduction r v.reduction
    let D := InstanceData.Reduction.Native.replayData r v w.val reps B
    let X := InstanceData.Reduction.instanceData r (v.data w.val)
    let N := ReductionNumbers.decode r.base (InstanceData.Reduction.root r (v.data w.val)) a.global w.val
    RecordBudget l D w.val same X N.globalError := by
  intro l D X N
  let b := pairingWitness r v a w
  let p := onReduction r v a
  let F := InstanceData.Reduction.Native.shape r (v.data w.val)
  have facts : p.ModalFacts b.val F := p.modalFacts_of_witness ProfileKey.azimuthOrder b F modes regular symmetry
  have coverage : SupportChecks (D := l.withCharges w.val D same) X.actuatorModes
      (l.decodeWithPins w.val D same) :=
    supportChecks_on_replay r v w.val reps B same (reductionSupport_of_witness r v a w)
  exact budget_on_replay r v a b reps B same facts pin cell coverage

end
end AlpogeBuckmaster.Translation.PairSurrogate.Native
