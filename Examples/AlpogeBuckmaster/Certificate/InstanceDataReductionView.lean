import Certificate.InstanceDataModelLink
import Certificate.ReductionAdjoint

namespace AlpogeBuckmaster.Translation.InstanceData.ReductionView
open NumericalCertificates
open private dataMap from Certificate.AppendBlock
open private liftRefs inputRefs from NumericalCertificates.DSL

abbrev modelLayout (s : ReductionAdjoint.Layout n) (ms : InstanceModel.Layout n) : ModelCandidate.Layout n :=
  ⟨ReferenceInstantiation.rowLayout s.base.base, ms⟩

abbrev reductionWidth (s : ReductionAdjoint.Layout n) := (ReductionAdjoint.Data s).shape.head!
abbrev appendedWidth (s : ReductionAdjoint.Layout n) (ms : InstanceModel.Layout n) (width : ℕ) :=
  ModelCandidate.modelWidth (modelLayout s ms) + width
abbrev Data (s : ReductionAdjoint.Layout n) (ms : InstanceModel.Layout n) (width : ℕ) :=
  AppendBlock.Data (reductionWidth s) (appendedWidth s ms width)

abbrev cellWidth (s : ReductionAdjoint.Layout n) :=
  GivenCandidate.cellWidth (ReferenceInstantiation.rowLayout s.base.base)
abbrev scaledEnd (s : ReductionAdjoint.Layout n) := cellWidth s + ReferenceInstantiation.scaledWidth s.base.base

def reductionInput (s : ReductionAdjoint.Layout n) (ms : InstanceModel.Layout n) (width : ℕ) :
    TensorMap [Data s ms width] [ReductionAdjoint.Data s] :=
  AppendBlock.prefixMap (reductionWidth s) (appendedWidth s ms width)

/-- Read the original cell prefix, the scaled reference at its instantiation
offset, and the appended model and weights. The projection stores no new entries. -/
def modelLinkInput (s : ReductionAdjoint.Layout n) (ms : InstanceModel.Layout n) (width : ℕ) :
    TensorMap [Data s ms width] [ModelLink.Data (modelLayout s ms) width] :=
  let total := (ModelLink.Data (modelLayout s ms) width).shape.head!
  let ref := ReferenceInstantiation.width s.base.base
  tensorMap [w] =>
    letTensor view : ModelLink.Data (modelLayout s ms) width := ∑ᵀ (i) over [w[j] as z] =>
      let cell := ProfileField.before i (cellWidth s) total
      let scaled := ProfileField.before i (scaledEnd s) total
      let offset := (scaled-cell)*(.integer ref-.integer (cellWidth s)) +
        (1-scaled)*(.integer (reductionWidth s)-.integer (scaledEnd s))
      δ[j,i+offset] * z;
    yieldTensors [view]

def modelLinkArgs (s : ReductionAdjoint.Layout n) (ms : InstanceModel.Layout n) (width : ℕ) :
    TensorMap (Data s ms width :: ReductionAdjoint.Tests s)
      (ModelLink.Data (modelLayout s ms) width :: ReductionAdjoint.Tests s) :=
  (dataMap (modelLinkInput s ms width) (ReductionAdjoint.Tests s)).pairMaps
    (.ret (liftRefs _ (inputRefs (ReductionAdjoint.Tests s))))

end AlpogeBuckmaster.Translation.InstanceData.ReductionView
