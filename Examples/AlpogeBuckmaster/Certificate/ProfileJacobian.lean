import Certificate.ProfileHessian

namespace AlpogeBuckmaster.Translation.ProfileField

open NumericalCertificates RealNode ComplexNode VelocityHessian
open FourierReference (Representative orbitAllMap diagonalReflector)
open private sumMaps from Auxiliary.FourierReferenceTensor
open private basisQuery from Certificate.VelocityHessian
open private flipSign from Certificate.ProfileHessian

abbrev jacobianIndex : Fin 3 × Fin 3 ≃ Fin 9 := finProdFinEquiv

private def jacobianColumn (j : Fin 3) : TensorMap VelocityProduct.VectorJet [CVec 9] :=
  tensorMap [_u,uv,_uw,_uvw] =>
    letTensor out : CVec 9 := ∑ᵀ (k) over [uv[i] as x] =>
      x * δ[k,.integer j.val+3*i];
    yieldTensors [out]

def jacobianRepresentative (c : Chart) : Representative c 9 :=
  fun r => sumMaps (List.ofFn fun j : Fin 3 =>
    ((basisQuery c r j j).pipeMaps
      (directionJet c r (memberPhaseHess c r) (memberReducedHess c r))).pipeMaps
        (jacobianColumn j))

private def jacobianSign (i : Fin 9) : ℤ :=
  let (a,b) := jacobianIndex.symm i
  flipSign a * flipSign b

private def jacobianReal : TensorMap [CVec 9,R0] [DefectFields.J3] :=
  tensorMap [flat,gateValue] =>
    letTensor out : DefectFields.J3 := ∑ᵀ (i,j) over [flat[k] as x,gateValue] =>
      gateValue * x.re * δ[k,j+3*i];
    yieldTensors [out]

/-- Cartesian Jacobian of the packed profile, with a common zero value on
the excluded mirror-knot set. Its ordinary derivative is recovered almost everywhere. -/
def givenJacobianMap (c : Chart) (rs : List Member) :
    TensorMap [Data c rs,Vec c.parameters,R0,Vec 3] [DefectFields.J3] :=
  ((orbitAllMap c rs (jacobianRepresentative c) (diagonalReflector jacobianSign)).pairMaps
    (hessianMask c rs)).pipeMaps jacobianReal

end AlpogeBuckmaster.Translation.ProfileField
