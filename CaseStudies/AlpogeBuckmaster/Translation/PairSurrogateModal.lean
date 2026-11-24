import Translation.PairSurrogateReduction
import Translation.PairSurrogateSupport

namespace AlpogeBuckmaster.Translation.PairSurrogate.Native

open NumericalCertificates RealNode CellCalculusRecord
open Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellLayerSystem
open Breakdown.CellReduction.Instantiation FourierReference
noncomputable section

/-- Each modal identity is read from the ordinary field witness projected
through the certified compact actuator block. -/
theorem PackedLayout.modalFacts_of_witness {l : FiniteLayout P s k} (a : PackedLayout l) (m : ℕ)
    (w : (a.certificate m).witness) (F : GivenShapeEntry k)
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
        ConjugateKeys Q D ∧ FlipKeys Q D) : a.ModalFacts w.val F := by
  let b := a.actuators
  let compact := a.actuatorWitness m w
  let field (i : Fin k) := ProfileField.compactField_base (b.chart i) (b.members i) (b.edge i)
    (ActuatorSupport.fieldWitness b compact i)
  exact ⟨fun i => modes _ _ (field i), fun i => regular _ _ (field i),
    fun i => (symmetry _ _ (field i)).1, fun i => (symmetry _ _ (field i)).2⟩

/-- Add the signed label coverage test to the original pairing certificate.
Its numerical data and all original query rows use the same tensor. -/
def reductionCertificate (r : ReductionLayout n width c e m)
    (v : InstanceData.Reduction.Native.Sources r P)
    {l : FiniteLayout P (InstanceData.Reduction.rowLayout r).rowShift (InstanceData.Reduction.parameters r)}
    (a : PackedLayout l) : Certificate P Tests :=
  certificate (reductionSupportRow r v :: (onReduction r v a).tests ProfileKey.azimuthOrder)

/-- Recover the pairing witness from the combined certificate. -/
def pairingWitness (r : ReductionLayout n width c e m)
    (v : InstanceData.Reduction.Native.Sources r P)
    {l : FiniteLayout P (InstanceData.Reduction.rowLayout r).rowShift (InstanceData.Reduction.parameters r)}
    (a : PackedLayout l)
    (w : (reductionCertificate r v a).witness) : ((onReduction r v a).certificate ProfileKey.azimuthOrder).witness := by
  let b := (onReduction r v a).certificate ProfileKey.azimuthOrder
  refine ⟨w.val, fun xs h => ?_⟩
  have pass : ((reductionSupportRow r v).inter b.conclusion).Mem w.val xs := w.property xs h
  exact ((Region.inter_mem _ _ _ _).mp pass).2

theorem reductionSupport_of_witness (r : ReductionLayout n width c e m)
    (v : InstanceData.Reduction.Native.Sources r P)
    {l : FiniteLayout P (InstanceData.Reduction.rowLayout r).rowShift (InstanceData.Reduction.parameters r)}
    (a : PackedLayout l)
    (w : (reductionCertificate r v a).witness) : ReductionSupport r v :=
  reductionSupport_of_pass r v w.val _
    (project (reductionSupportRow r v :: (onReduction r v a).tests ProfileKey.azimuthOrder) w
      (reductionSupportRow r v) List.mem_cons_self 0 0 1 1 zero_lt_one zero_lt_one)

set_option maxHeartbeats 1400000 in
/-- From one supported pairing witness, the original compact coefficient
blocks supply the paper surrogate and its combined cell budget. -/
theorem supportedBudget_on_reduction (r : ReductionLayout n width c e m)
    (v : InstanceData.Reduction.Native.Sources r P) (a : PackedLayout v.cells)
    (w : (reductionCertificate r v a).witness)
    (reps : Finset (ℤ × ℤ)) (O : OffsetExpansionEntry (InstanceData.Reduction.parameters r))
    (same : v.cells.toLayout.mesh w.val = (InstanceData.Reduction.Native.decodedData r v w.val reps O).mesh)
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
      (v.cells.withCharges w.val (InstanceData.Reduction.Native.decodedData r v w.val reps O) same))
    (cell : CellCalculus.CellCalculusConditions
      (v.cells.withCharges w.val (InstanceData.Reduction.Native.decodedData r v w.val reps O) same)
      (v.cells.decode w.val (InstanceData.Reduction.Native.decodedData r v w.val reps O) same)) :
    let D := InstanceData.Reduction.Native.decodedData r v w.val reps O
    let X := InstanceData.Reduction.paperInstance r (v.data w.val)
    let N := ReductionNumbers.decode r.base (InstanceData.Reduction.root r (v.data w.val)) a.global w.val
    RecordBudget v.cells D w.val same X N.globalError := by
  intro D X N
  let b := pairingWitness r v a w
  let p := onReduction r v a
  let F := InstanceData.Reduction.Native.shape r (v.data w.val)
  have facts : p.ModalFacts b.val F := p.modalFacts_of_witness ProfileKey.azimuthOrder b F modes regular symmetry
  have coverage : SupportChecks (D := v.cells.withCharges w.val D same) X.actuatorModes
      (v.cells.decodeWithPins w.val D same) :=
    supportChecks_on_reduction r v w.val reps O same (reductionSupport_of_witness r v a w)
  exact budget_on_reduction r v a b reps O same facts pin cell coverage

end
end AlpogeBuckmaster.Translation.PairSurrogate.Native
