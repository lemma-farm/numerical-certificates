import Certificate.InstanceDataPins
import Certificate.JetSpline

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open NumericalCertificates RealNode
open InstanceDataPins (Coefficients)

private def axisEntry (d : ℕ) (a i : Expr V .int) (lo hi : Expr V .real) : Expr V .real :=
  Expr.sumRange (d+1) fun p =>
    Expr.sumRange (d+1) fun q =>
      δ[a, .integer p] * δ[i, .integer q] *
        JetSpline.affinePower p q (-(lo+hi)/(hi-lo)) (2/(hi-lo))

private def axisTable (d : ℕ) (lo hi : Slot Γ R0) : Step Γ (Mat (d+1) (d+1)) :=
  ∑ᵀ (a,i) over [lo,hi] => axisEntry d a i lo hi

/-- Expand the reference-coordinate polynomial in physical monomials. -/
def referenceToPhysical (d : ℕ) :
    TensorMap [Coefficients d,R0,R0,R0,R0] [Coefficients d] :=
  tensorMap [f,rlo,rhi,zlo,zhi] =>
    letTensor R : Mat (d+1) (d+1) := axisTable d rlo rhi;
    letTensor Z : Mat (d+1) (d+1) := axisTable d zlo zhi;
    letTensor out : Coefficients d := ∑ᵀ (i,j) over [f[a,b],R[a,i],Z[b,j]] =>
      f * Expr.toComplex (R*Z);
    yieldTensors [out]

end AlpogeBuckmaster.Translation.AssemblyGamma
