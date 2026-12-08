import Certificate.WeightDerivativeBranchMap
import Certificate.WeightCartesianTableJet
import Certificate.WeightDerivativeHessianRows
import Certificate.WeightDerivativeMaximum
import Certificate.WeightDerivativeOriginMap

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode Splines

abbrev CartesianWeightJet := [R0,Vec 3,Mat 3 3]

def weightBranchJet (decay : ℕ) (upper : Bool) (i : Fin nt) (j : Fin nx) :
    TensorMap (BranchInputs nt nx dt dx) CartesianWeightJet :=
  let arguments : TensorMap (BranchInputs nt nx dt dx) [Coeffs nt nx dt dx,R0,R0,Vec 3,R0] :=
    tensorMap [c,_tk,_xk,y,L,t,x,_z] => yieldTensors [c,t,x,y,L]
  arguments.pipeMaps (weightTableCartesianJet decay upper i j)

private def weightInsideNorm (decay : ℕ) (upper : Bool) (i : Fin nt) (j : Fin nx)
    (norm : TensorMap CartesianWeightJet [R0]) : TensorMap (BranchInputs nt nx dt dx) [R0] :=
  ((branchIncident i j).pairMaps ((weightBranchJet decay upper i j).pipeMaps norm))
    |>.pipeMaps maskBranchValue

private abbrev WeightBranch (b : ScalarBlock width) :=
  (Fin b.radial × Fin b.upper) ⊕ (Fin b.radial × Fin b.lower)

private def weightBranches (b : ScalarBlock width) : List (WeightBranch b) :=
  ((List.finRange b.radial).product (List.finRange b.upper)).map Sum.inl ++
    ((List.finRange b.radial).product (List.finRange b.lower)).map Sum.inr

private def weightBranchNormMap (length : Fin width) (b : ScalarBlock width) (decay : ℕ)
    (norm : TensorMap CartesianWeightJet [R0]) : WeightBranch b → TensorMap (DerivativeQuery width) [R0]
  | .inl (i,j) => (upperBranchInputs length b).pipeMaps (weightInsideNorm decay true i j norm)
  | .inr (i,j) => (lowerBranchInputs length b).pipeMaps (weightInsideNorm decay false i j norm)

def weightBranchMaximumMap (length : Fin width) (b : ScalarBlock width) (decay : ℕ)
    (norm : TensorMap CartesianWeightJet [R0]) : TensorMap (DerivativeQuery width) [R0] :=
  maxScalarMaps ((weightBranches b).map (weightBranchNormMap length b decay norm))

private def weightGradientRows : TensorMap CartesianWeightJet [R0] :=
  (tensorMap [_f,g,_H] => yieldTensors [g] : TensorMap CartesianWeightJet [Vec 3]).pipeMaps
    gradientNormRows

private def weightHessianRows : TensorMap CartesianWeightJet [R0] :=
  (tensorMap [_f,_g,H] => yieldTensors [H] : TensorMap CartesianWeightJet [Mat 3 3]).pipeMaps
    hessianUpperRows

private def weightRadius (length : Fin width) : TensorMap (DerivativeQuery width) [R0] :=
  (boundCoordinates length length).pipeMaps
    (tensorMap [r,_z,_t,_x,_negx,_atOrigin] => yieldTensors [r])

def chooseOriginValue : TensorMap [R0,R0,R0] [R0] :=
  tensorMap [radius,origin,other] =>
    letTensor result : R0 := ∑ᵀ over [radius,origin,other] =>
      origin+(radius/radius)*(other-origin);
    yieldTensors [result]

private def withOriginValue (length : Fin width)
    (origin other : TensorMap (DerivativeQuery width) [R0]) : TensorMap (DerivativeQuery width) [R0] :=
  ((weightRadius length).pairMaps (origin.pairMaps other)).pipeMaps chooseOriginValue

/-- The epsilon and mu derivative bound keeps all cells incident to the
point, with the first-row slope used at the physical origin. -/
def packedGradientBoundMap (length : Fin width) (b : ScalarBlock width) (decay : ℕ) :
    TensorMap (DerivativeQuery width) [R0] :=
  withOriginValue length (packedOriginGradientBoundMap length b decay)
    (weightBranchMaximumMap length b decay weightGradientRows)

/-- The convection Hessian bound uses the finite spectral or Frobenius
formula in each incident cell, with a zero bound for the constant core at the origin. -/
def packedHessianBoundMap (length : Fin width) (b : ScalarBlock width) :
    TensorMap (DerivativeQuery width) [R0] :=
  let zero : TensorMap (DerivativeQuery width) [R0] :=
    tensorMap [_w,_y] =>
      letTensor result : R0 := ∑ᵀ over [] => 0;
      yieldTensors [result]
  withOriginValue length zero (weightBranchMaximumMap length b 0 weightHessianRows)

end AlpogeBuckmaster.Translation.WeightEnclosure
