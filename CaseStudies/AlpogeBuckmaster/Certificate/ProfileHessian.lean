import Certificate.VelocityHessian
import Certificate.MemberReducedHess
import Certificate.MirrorKnotMask
import Translation.MemberPhaseHessProgram
import Auxiliary.FourierReferenceReflection
import Certificate.FarField

namespace AlpogeBuckmaster.Translation.ProfileField

open NumericalCertificates RealNode ComplexNode VelocityHessian
open FourierReference (Representative orbitAllMap orbitModeMap diagonalReflector)

def hessianRepresentative (c : Chart) : Representative c 27 :=
  representative c (fun r => directionJet c r (memberPhaseHess c r) (memberReducedHess c r))

private def flipSign (i : Fin 3) : ℤ := if i = 0 then 1 else -1

def hessianReflectSign (i : Fin 27) : ℤ :=
  let (a,b,d) := index.symm i
  flipSign a * flipSign b * flipSign d

def hessianMask (c : Chart) (rs : List Member) :
    TensorMap [Data c rs,Vec c.parameters,R0,Vec 3] [R0] :=
  let input : TensorMap [Data c rs,Vec c.parameters,R0,Vec 3] [Data c rs,Vec 3] :=
    tensorMap [w,_q,_σ,y] => yieldTensors [w,y]
  input.pipeMaps (knotMask c rs)

/-- Physical Hessian of the packed reference, with its prescribed knot zeros. -/
def givenHessianMap (c : Chart) (rs : List Member) :
    TensorMap [Data c rs,Vec c.parameters,R0,Vec 3] [DefectFields.H3] :=
  ((orbitAllMap c rs (hessianRepresentative c) (diagonalReflector hessianReflectSign)).pairMaps
    (hessianMask c rs)).pipeMaps maskedPhysical

/-- The complex Hessian coefficient selected by its physical harmonic. -/
def hessianModeMap (c : Chart) (rs : List Member) (ξ : ℤ × ℤ) :
    TensorMap [Data c rs,Vec c.parameters,R0,Vec 3] [FarFieldVort.HessianMode] :=
  ((orbitModeMap c rs ξ (hessianRepresentative c) (diagonalReflector hessianReflectSign)).pairMaps
    (hessianMask c rs)).pipeMaps maskedMode

private abbrev MeanInputs (c : Chart) (rs : List Member) := [Data c rs,Vec c.parameters,R0,R0]

private def meanHead (c : Chart) (rs : List Member) :
    TensorMap (MeanInputs c rs) [Data c rs,Vec c.parameters,R0] :=
  tensorMap [w,q,_r,_z] =>
    letTensor σ : R0 := ∑ᵀ over [] => 0;
    yieldTensors [w,q,σ]

private def meanPlane (c : Chart) (rs : List Member) :
    TensorMap (MeanInputs c rs) [Data c rs,R0,R0] :=
  tensorMap [w,_q,r,z] => yieldTensors [w,r,z]

/-- The zero Fourier mode of vorticity gradient at a plane point,
computed by contracting the same packed Hessian coefficients. -/
def meanVorticityMap (c : Chart) (rs : List Member) :
    TensorMap (MeanInputs c rs) [CMat 3 3] :=
  ((meanHead c rs).pairMaps ((meanPlane c rs).pipeMaps (FarField.planePointMap (Data c rs)))).pipeMaps
    ((hessianModeMap c rs (0,0)).pipeMaps FarFieldVort.curlMode)

end AlpogeBuckmaster.Translation.ProfileField
