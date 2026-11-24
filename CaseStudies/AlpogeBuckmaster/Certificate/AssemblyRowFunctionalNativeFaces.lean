import Certificate.CellPolynomials
import Certificate.ComplexNode

namespace AlpogeBuckmaster.Translation.AssemblyRows
open NumericalCertificates RealNode ComplexNode
open CellPolynomials (C0)

/-- Contract the selected test coefficients with the two exact strip moment vectors. -/
def faceRowContract (d : ℕ) : TensorMap [CMat (d+1) (d+1), Vec (d+1), Vec (d+1), R0] [C0] :=
  tensorMap [test, radial, height, factor] =>
    letTensor value : C0 := ∑ᵀ over [test[i,j] as c, radial[i] as r, height[j] as z, factor] =>
      Expr.pair c.re (-c.im) * Expr.toComplex (r*z*factor);
    yieldTensors [value]

end AlpogeBuckmaster.Translation.AssemblyRows
