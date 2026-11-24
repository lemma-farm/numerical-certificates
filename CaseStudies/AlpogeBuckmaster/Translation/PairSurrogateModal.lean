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

end
end AlpogeBuckmaster.Translation.PairSurrogate.Native
