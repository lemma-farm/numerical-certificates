import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.CertificateScalars

open NumericalCertificates RealNode

/-- The three defect-bound comparisons and the size budget share one parameter
and its target-gap vector. The coercivity and size scalars come from the common table. -/
def defectSize (k : ℕ) :
    TensorMap [R0, R0, R0, Vec k, R0, R0, R0, R0, R0, R0] [R0, R0, R0, R0] :=
  tensorMap [defectBound, defectRowBound, defectMax, targetGap,
      coerciveL2, coercivePin, rowBound, gapSize, sizeBound, ε] =>
    letTensor targetSq : R0 := ∑ᵀ over [targetGap[i] as x] => x ^ 2;
    letTensor defectNonneg : R0 := ∑ᵀ over [defectBound, ε] => defectBound + ε;
    letTensor rowsNonneg : R0 := ∑ᵀ over [defectRowBound, ε] => defectRowBound + ε;
    letTensor defectLe : R0 := ∑ᵀ over [defectMax, defectBound, ε] => defectMax - defectBound + ε;
    letTensor size : R0 :=
      ∑ᵀ over [coerciveL2, rowBound, gapSize, sizeBound, defectBound, defectRowBound, coercivePin, targetSq, ε] =>
        (1 - (coerciveL2 + rowBound) * gapSize) * sizeBound
          - (coerciveL2 * defectBound + defectRowBound + coercivePin * Expr.sqrt targetSq) + ε;
    yieldTensors [defectNonneg, rowsNonneg, defectLe, size]

/-- Signs for one active adjoint. These are independent of the parameter. -/
def adjointSigns : TensorMap [R0, R0, R0, R0] [R0, R0, R0] :=
  tensorMap [l2, defect, quad, ε] =>
    letTensor l2Nonneg : R0 := ∑ᵀ over [l2, ε] => l2 + ε;
    letTensor defectNonneg : R0 := ∑ᵀ over [defect, ε] => defect + ε;
    letTensor quadNonneg : R0 := ∑ᵀ over [quad, ε] => quad + ε;
    yieldTensors [l2Nonneg, defectNonneg, quadNonneg]

/-- The inclusion inequality for one active adjoint and one parameter.
The actuator-error vector is provided by the corresponding pairing block. -/
def adjointInclusion (k : ℕ) :
    TensorMap [Vec k, R0, R0, R0, R0, R0, R0, R0, R0] [R0] :=
  tensorMap [actuatorError, quad, defect, offset, scale, radius, sizeBound, multiplierWeight, ε] =>
    letTensor errorSq : R0 := ∑ᵀ over [actuatorError[i] as x] => x ^ 2;
    letTensor inclusion : R0 :=
      ∑ᵀ over [quad, defect, offset, scale, radius, sizeBound, multiplierWeight, errorSq, ε] =>
        |scale| * radius - (quad * (2 * sizeBound)^2 + 2 * sizeBound *
          Expr.sqrt (defect ^ 2 + (Expr.sqrt errorSq / multiplierWeight)^2) + offset) + ε;
    yieldTensors [inclusion]

end AlpogeBuckmaster.Translation.CertificateScalars
