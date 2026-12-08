import Certificate.OffsetEnclosurePrograms
import Certificate.ProfileJacobian
import Certificate.ProfileHessian

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates RealNode ProfileField DefectFields
open InstantiationCandidate (Layout)
open private FieldSpec.payload from Certificate.ProfileField
open private velocityCoefficientData from Certificate.OffsetEnclosureFields

def profileSpatial (c : Chart) (rs : List Member) :
    TensorMap [ProfileField.Data c rs,Vec c.parameters,R0,V3] [J3,H3] :=
  (givenJacobianMap c rs).pairMaps (givenHessianMap c rs)

private def fixedSpatial (s : Layout n) (f : FieldSpec) (off : ℕ) : SpatialJet s :=
  (velocityInputs s).pipeMaps <| (velocityCoefficientData s f off).pipeMaps <|
    profileSpatial (f.chart (shiftLayout s).chart) f.members

def centreSpatial (s : Layout n) : SpatialJet s :=
  fixedSpatial s (shiftLayout s).centre (header (shiftLayout s).chart)

def tangentSpatial (s : Layout n) (i : Fin (count s)) : SpatialJet s :=
  let l := shiftLayout s
  let j := i.cast l.arity.symm
  fixedSpatial s (l.tangents.get j)
    (header l.chart + FieldSpec.payload l.centre + ((l.tangents.take j.val).map FieldSpec.payload).sum)

private def movingSpatialPart (s : Layout n) (f : FieldSpec) (off : ℕ) :
    TensorMap (Family s :: Query s) [J3,H3] :=
  let c := f.chart (shiftLayout s).chart
  let input : TensorMap (Family s :: Query s) [ProfileField.Data c f.members,Vec c.parameters,R0,Vec 3] :=
    tensorMap [w,q,t,y] =>
      letTensor data : ProfileField.Data c f.members := ProfileField.extract _ f off w;
      yieldTensors [data,q,t,y]
  input.pipeMaps (profileSpatial c f.members)

private def addSpatial : TensorMap [J3,H3,J3,H3,R0] [J3,H3] :=
  tensorMap [j,h,a,b,q] =>
    letTensor jac : J3 := ∑ᵀ (i,l) over [j[i,l] as x,a[i,l] as y,q] => x+q*y;
    letTensor hess : H3 := ∑ᵀ (i,l,k) over [h[i,l,k] as x,b[i,l,k] as y,q] => x+q*y;
    yieldTensors [jac,hess]

private def movingCentre (s : Layout n) : TensorMap (Family s :: Query s) [J3,H3] :=
  movingSpatialPart s (shiftLayout s).centre (header (shiftLayout s).chart)

private def movingTangent (s : Layout n) (i : Fin (count s)) : TensorMap (Family s :: Query s) [J3,H3] :=
  let l := shiftLayout s
  let j := i.cast l.arity.symm
  let off := header l.chart + FieldSpec.payload l.centre + ((l.tangents.take j.val).map FieldSpec.payload).sum
  movingSpatialPart s (l.tangents.get j) off

private def spatialWeight (s : Layout n) (i : Fin (count s)) : TensorMap (Family s :: Query s) [R0] :=
  tensorMap [_base,q,_t,_y] =>
    letTensor w : R0 := ShiftEnclosure.readAt q i.val;
    yieldTensors [w]

private def sumSpatial (s : Layout n) : List (Fin (count s)) → TensorMap (Family s :: Query s) [J3,H3]
  | [] => movingCentre s
  | i :: tail =>
    ((sumSpatial s tail).pairMaps ((movingTangent s i).pairMaps (spatialWeight s i))).pipeMaps addSpatial

/-- The spatial jet differentiates only space. Every term therefore keeps
the same affine weight and the phase supplied by the original query. -/
def movingSpatial (s : Layout n) : SpatialJet s :=
  (velocityInputs s).pipeMaps (sumSpatial s (List.finRange (count s)))

def coefficientProgram (s : Layout n) : Coefficient (count s) → FieldMap s [V3] :=
  coefficient s (centreSpatial s) (tangentSpatial s)

def defectProgram (s : Layout n) : FieldMap s [V3] := movingDefect s (movingSpatial s)

end AlpogeBuckmaster.Translation.OffsetEnclosure
