import Certificate.WeightDerivativeBoundMap
import Certificate.WeightDerivativeShare
import Certificate.WeightEnclosureClass

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure
open NumericalCertificates RealNode ComplexNode
open WeightEnclosure

abbrev EpsPhysical := List.replicate 11 R0
abbrev MuPhysical := List.replicate 6 R0
abbrev ClassPhysical := List.replicate 4 R0
abbrev CommonPhysical := List.replicate 4 R0

private def physicalReal (i : Fin width) : TensorMap (DerivativeQuery width) [R0] :=
  tensorMap [w,_y] =>
    letTensor v : R0 := CellRows.endpoint w i.val;
    yieldTensors [v]

/-- Read the epsilon weight, gradient bound, eight step fields, and speed
from their original slots. -/
def epsPhysicalMap (s : Layout width c e m) (b : BoundLayout width e m) (i : Fin e) :
    TensorMap (DerivativeQuery width) EpsPhysical :=
  let p := s.eps i
  let step := chartStepInput s.length
  (chartScalarInput s.length p.weight 1).pairMaps <|
    (packedGradientBoundMap s.length p.weight 1).pairMaps <|
    (step p.share1).pairMaps <| (step p.share2).pairMaps <| (step p.len).pairMaps <|
    (step p.t0).pairMaps <| (step p.t1).pairMaps <| (step p.t2).pairMaps <|
    (step p.t3).pairMaps <| (step p.scale).pairMaps <| chartBoundInput s.length (b.epsSpeed i)

/-- Read the mu weight, gradient bound, two step fields, eta, and speed. -/
def muPhysicalMap (s : Layout width c e m) (b : BoundLayout width e m) (i : Fin m) :
    TensorMap (DerivativeQuery width) MuPhysical :=
  let p := s.mu i
  (chartScalarInput s.length p.weight 2).pairMaps <|
    (packedGradientBoundMap s.length p.weight 2).pairMaps <|
    (chartStepInput s.length p.share).pairMaps <|
    (chartStepInput s.length p.t4).pairMaps <|
    (physicalReal p.eta).pairMaps <| chartBoundInput s.length (b.muSpeed i)

/-- The class-specific strain and vorticity fields, followed by their
Hessian bounds. -/
def classPhysicalMap (s : Layout width c e m) (i : Fin c) :
    TensorMap (DerivativeQuery width) ClassPhysical :=
  (chartScalarInput s.length (s.strain i) 0).pairMaps <|
    (chartScalarInput s.length (s.vorticity i) 0).pairMaps <|
    (packedHessianBoundMap s.length (s.strain i)).pairMaps <|
      packedHessianBoundMap s.length (s.vorticity i)

/-- Select the same class for all four outputs at a resolved harmonic. -/
def labelClassPhysicalMap (s : Layout width c e m) :
    TensorMap (ShareQuery width) ClassPhysical :=
  (selectClassMap s (fun i => chartScalarInput s.length (s.strain i) 0)).pairMaps <|
    (selectClassMap s (fun i => chartScalarInput s.length (s.vorticity i) 0)).pairMaps <|
    (selectClassMap s (fun i => packedHessianBoundMap s.length (s.strain i))).pairMaps <|
      selectClassMap s (fun i => packedHessianBoundMap s.length (s.vorticity i))

/-- Shared coercivity constants and pointwise vorticity bounds. -/
def commonPhysicalMap (s : Layout width c e m) (b : BoundLayout width e m) :
    TensorMap (DerivativeQuery width) CommonPhysical :=
  (physicalReal s.coercivity).pairMaps <| (physicalReal s.cMu).pairMaps <|
    (chartBoundInput s.length b.supVorticity).pairMaps <|
      chartBoundInput s.length b.supVorticityGradient

end AlpogeBuckmaster.Translation.CoefficientEnclosure
