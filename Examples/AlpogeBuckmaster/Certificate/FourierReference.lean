import Auxiliary.FourierReferenceTensor
import Certificate.ReferenceInstantiation

namespace AlpogeBuckmaster.Translation.FourierReference

open NumericalCertificates RealNode
open InstantiationCandidate (Layout)

/-- The ordinary reference coefficient read from the shared cell candidate. -/
def referenceVelocityMap (s : Layout n) (ξ : ℤ × ℤ) :
    TensorMap [ReferenceInstantiation.Data s, R0, Vec 3] [ProfileKey.C3] :=
  let c := ReferenceInstantiation.chart s
  let keep : TensorMap [ReferenceInstantiation.Data s, R0, Vec 3] [ReferenceInstantiation.Data s] :=
    .ret (.cons .here .nil)
  let query : TensorMap [ReferenceInstantiation.Data s, R0, Vec 3] [Vec c.parameters, R0, Vec 3] :=
    tensorMap [_w,σ,y] =>
      letTensor q : Vec c.parameters := ∑ᵀ (i) over [] => 0;
      yieldTensors [q,σ,y]
  ((keep.pipeMaps (ReferenceInstantiation.referenceInput s)).pairMaps query).pipeMaps
    (velocityMap c (ReferenceInstantiation.members s) ξ)

end AlpogeBuckmaster.Translation.FourierReference
