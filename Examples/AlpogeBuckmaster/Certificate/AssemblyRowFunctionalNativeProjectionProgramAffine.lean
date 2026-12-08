import Certificate.AssemblyRowFunctionalNativeProjectionProgram
import Certificate.AssemblyGammaNativePinAffine

namespace AlpogeBuckmaster.Translation.AssemblyRows.ProjectionProgram

open NumericalCertificates AssemblyGamma
open InstanceDataPins (Coefficients)

def singletonColumn (d : ℕ) : TensorMap [Coefficients d] [PolyColumns 1 1 d] :=
  tensorMap [f] =>
    letTensor col : PolyColumns 1 1 d := ∑ᵀ (r,c,i,j) over [f[i,j]] => f;
    yieldTensors [col]

/-- Use the same affine expansion used by the other physical moment kernels. -/
def referenceColumnMap {P : TensorTy} {d : ℕ}
    (coef : TensorMap [P] [Coefficients d]) (walls : TensorMap [P] Walls) :
    TensorMap [P] [PolyColumns 1 1 d] :=
  ((coef.pairMaps walls).pipeMaps (referenceToPhysical d)).pipeMaps (singletonColumn d)

private def zeroColumn (P : TensorTy) : TensorMap [P] [PolyColumns 1 1 0] :=
  tensorMap [_w] =>
    letTensor z : PolyColumns 1 1 0 := ∑ᵀ over [] => 0;
    yieldTensors [z]

/-- On an off-axis cell the bulk source has one extra factor of physical radius. -/
def weightedSourceMap {P : TensorTy} {d : ℕ}
    (coef : TensorMap [P] [Coefficients d]) (walls : TensorMap [P] Walls) (axis : Bool) :
    TensorMap [P] [PolyColumns 1 1 (max (d+1) 0)] :=
  ((referenceColumnMap coef walls).pairMaps (zeroColumn P)).pipeMaps
    (tailColumns 1 1 d 0 (!axis))

end AlpogeBuckmaster.Translation.AssemblyRows.ProjectionProgram
