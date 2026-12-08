import Certificate.InstanceDataReduction
import Certificate.FourierReferenceSecant

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction

open NumericalCertificates RealNode ComplexNode FourierReference
open private dataMap from Certificate.AppendBlock
open private liftRefs inputRefs from NumericalCertificates.DSL

/-- Read the existing reference prefix from the cumulative reduction tensor. -/
def secantReferenceInput (s : Layout n width c nE nM) :
    TensorMap [Data s] [ReferenceInstantiation.Data s.base.base.base] :=
  let b := s.base.base
  let a := b.base
  (potentialInput s).pipeMaps
    ((AppendBlock.prefixMap (LinkedPotentials.width b) b.extraWidth).pipeMaps
      (AppendBlock.prefixMap (ReductionCandidate.width a) (ReductionCandidate.linksWidth a)))

def secantReferenceArgs (s : Layout n width c nE nM) :
    TensorMap [Data s,R0,Vec 3,R0] [ReferenceInstantiation.Data s.base.base.base,R0,Vec 3,R0] :=
  (dataMap (secantReferenceInput s) [R0,Vec 3,R0]).pairMaps (.ret (liftRefs _ (inputRefs [R0,Vec 3,R0])))

/-- The modal and physical stencils share the cumulative reference prefix. -/
def modalGradientIncrements (s : Layout n width c nE nM) (ξ : ℤ × ℤ) :
    TensorMap [Data s,R0,Vec 3,R0] [CVec 9] :=
  (secantReferenceArgs s).pipeMaps (gradientIncrementMap (referenceVelocityMap s.base.base.base ξ))

def modalCurlIncrements (s : Layout n width c nE nM) (ξ : ℤ × ℤ) :
    TensorMap [Data s,R0,Vec 3,R0] [CVec 3] :=
  (secantReferenceArgs s).pipeMaps (curlIncrementMap (referenceVelocityMap s.base.base.base ξ))

def physicalCurlIncrements (s : Layout n width c nE nM) :
    TensorMap [Data s,R0,Vec 3,R0] [CVec 3] :=
  (secantReferenceArgs s).pipeMaps (curlIncrementMap (referenceFieldMap s.base.base.base))

end AlpogeBuckmaster.Translation.InstanceData.Reduction
