import Certificate.AdjointDefectEnclosure

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure
open NumericalCertificates RealNode

abbrev PinMatrices (k : ℕ) : TensorTy := ⟨.real, [k,3,3]⟩

/-- The radial check takes a vector. Place the square root of the density in
its first coordinate so the subsequent norm square is the original density. -/
def densityVector : TensorMap [R0] [Vec 3] :=
  tensorMap [density] =>
    letTensor out : Vec 3 := ∑ᵀ (i) over [density] => δ[i, 0] * Expr.sqrt density;
    yieldTensors [out]

def matrixDensity : TensorMap [Mat 3 3] [R0] :=
  tensorMap [field] =>
    letTensor out : R0 := ∑ᵀ over [field[a,b] as u] => u ^ 2;
    yieldTensors [out]

def weightedDensity : TensorMap [Vec 3, Vec 3] [R0] :=
  tensorMap [position,field] =>
    letTensor radiusSq : R0 := ShiftEnclosure.normSq position;
    letTensor fieldSq : R0 := ShiftEnclosure.normSq field;
    letTensor out : R0 := ∑ᵀ over [radiusSq,fieldSq] => radiusSq * fieldSq;
    yieldTensors [out]

/-- The pin-cell matrices and the cylindrical derivatives are read as
separate tables. Charge the squared error of every entry. -/
def pinRoundDensity (k : ℕ) : TensorMap [PinMatrices k, PinMatrices k] [R0] :=
  tensorMap [pin,gradient] =>
    letTensor out : R0 := ∑ᵀ over [pin[l,a,b] as p,gradient[l,a,b] as g] => (p-g)^2;
    yieldTensors [out]

/-- The free-tangent term uses the transpose Jacobian applied to the adjoint. -/
def transposeVector : TensorMap [Mat 3 3, Vec 3] [Vec 3] :=
  tensorMap [gradient,adjoint] =>
    letTensor out : Vec 3 := ∑ᵀ (i) over [gradient[j,i] as a,adjoint[j] as b] => a*b;
    yieldTensors [out]

def freeDualDensity : TensorMap [Vec 3, Mat 3 3, Vec 3] [R0] :=
  let point : TensorMap [Vec 3, Mat 3 3, Vec 3] [Vec 3] :=
    tensorMap [y,_g,_z] => yieldTensors [y]
  let terms : TensorMap [Vec 3, Mat 3 3, Vec 3] [Mat 3 3,Vec 3] :=
    tensorMap [_y,g,z] => yieldTensors [g,z]
  (point.pairMaps (terms.pipeMaps transposeVector)).pipeMaps weightedDensity

end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
