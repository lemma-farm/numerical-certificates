import Certificate.InstanceDataReductionView
import Certificate.InstanceDataLinkedPins

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction
open NumericalCertificates
open private dataMap pull from Certificate.AppendBlock
open private liftRefs inputRefs from NumericalCertificates.DSL

structure Layout (n width c nE nM : ℕ) where
  base : ReductionAdjoint.Layout n
  model : InstanceModel.Layout n
  weights : WeightTableLayout width c (LinkedPotentials.parameters base.base) nE nM
  forms : WeightEnclosure.ShapeLayout weights.weights
  actuatorRange : ℕ

abbrev rowLayout (s : Layout n width c nE nM) := ReferenceInstantiation.rowLayout s.base.base.base
abbrev Data (s : Layout n width c nE nM) := ReductionView.Data s.base s.model width
abbrev Tests (s : Layout n width c nE nM) := ReductionAdjoint.Tests s.base

/-- The separate pin projection uses the existing nonempty potential catalog.
The shape/model view contributes no additional pin coefficients. -/
private def emptyPinLayout (P : TensorTy) (k n : ℕ) : InstanceDataPins.Layout P k n :=
  fun _ => {
    labels := fun _ => ∅
    coefficientLabels := fun _ => ∅
    polynomial := fun _ l => False.elim (Finset.notMem_empty l.val l.property) }

abbrev modelPins (s : Layout n width c nE nM) :=
  emptyPinLayout (ShapeCandidate.Data (rowLayout s)) (LinkedPotentials.parameters s.base.base) n

def modes (s : Layout n width c nE nM) : ModeLayout (LinkedPotentials.parameters s.base.base) nE nM :=
  ⟨ProfileKey.azimuthOrder, s.actuatorRange,
    fun i => fieldModes (((rowLayout s).actuator i).members.map ProfileField.CompactMember.rep),
    fun i => (s.weights.weights.eps i).modes,fun i => (s.weights.weights.mu i).modes⟩

def rootArgs (s : Layout n width c nE nM) :
    TensorMap (Data s :: Tests s) (ReductionAdjoint.Data s.base :: Tests s) :=
  (dataMap (ReductionView.reductionInput s.base s.model width) (Tests s)).pairMaps
    (.ret (liftRefs _ (inputRefs (Tests s))))

def potentialInput (s : Layout n width c nE nM) :
    TensorMap [Data s] [LinkedPotentials.Data s.base.base] :=
  let base := s.base
  let core := AppendBlock.prefixMap (ReductionAdjoint.width base) (AdjointEnclosure.blockWidth (ReductionAdjoint.enclosure base))
  let potential := AppendBlock.prefixMap (FrozenEnclosureCandidate.potentialsWidth base.base)
    (FrozenEnclosureCandidate.blockWidth base.base.base)
  (ReductionView.reductionInput base s.model width).pipeMaps (core.pipeMaps potential)

def pinArgs (s : Layout n width c nE nM) :
    TensorMap (Data s :: Tests s) [LinkedPotentials.Data s.base.base,R0] :=
  (dataMap (potentialInput s) (Tests s)).pairMaps (.ret (.cons (.next .here) .nil))

/-- The original reduction tests keep their prefix. Cell, model and weight
tests use a second view of that same prefix, while pin closure is checked
directly on the existing potential tables. -/
def certificate (s : Layout n width c nE nM) : Certificate (Data s) (Tests s) :=
  let root := ReductionAdjoint.certificate s.base
  let model := ModelLink.certificate (ReductionView.modelLayout s.base s.model)
    s.weights s.forms (modes s) (modelPins s)
  let pin := InstanceDataPins.certificate (LinkedPins.pinLayout s.base.base)
  ⟨pull (rootArgs s) root.premise,
    (pull (rootArgs s) root.conclusion).inter
      ((pull (ReductionView.modelLinkArgs s.base s.model width) model.conclusion).inter
        (pull (pinArgs s) pin.conclusion))⟩

end AlpogeBuckmaster.Translation.InstanceData.Reduction
