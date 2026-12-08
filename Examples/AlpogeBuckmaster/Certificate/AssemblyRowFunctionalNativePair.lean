import Certificate.CellPolynomials
import Certificate.ComplexNode

namespace AlpogeBuckmaster.Translation.AssemblyRows
open NumericalCertificates ComplexNode CellPolynomials

/-- Weighted complex pairing of two reference-coordinate polynomials. The
degrees can differ, so the decoder's original coefficient axes are preserved. -/
def rowPairKernel (d e : ℕ) :
    TensorMap [CMat (d+1) (d+1), CMat (e+1) (e+1), R0, R0, R0, R0] [C0] :=
  tensorMap [left, right, rlo, rhi, zlo, zhi] =>
    letTensor radial : ⟨.real,[d+e+1,d+e+1]⟩ := radialMoments (d+e) rlo rhi;
    letTensor height : ⟨.real,[d+e+1,d+e+1]⟩ := verticalMoments (d+e) zlo zhi;
    letTensor out : C0 := ∑ᵀ over [left[i,j] as a, right[k,l] as b, radial[i,k] as r, height[j,l] as z] =>
      a * Expr.pair b.re (-b.im) * Expr.toComplex (r*z);
    yieldTensors [out]

end AlpogeBuckmaster.Translation.AssemblyRows
