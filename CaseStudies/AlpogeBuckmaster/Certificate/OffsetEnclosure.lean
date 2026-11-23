import Certificate.CellIntegral
import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates RealNode

private def ballVolume (r : Expr V .real) : Expr V .real :=
  r ^ 3 * (Expr.pi * 4 / 3)

/-- Pointwise error in approximating the Cartesian pairing by the time polynomial. -/
def pairResidual : TensorMap [Vec 3, Vec 3, R0, R0, R0] [R0] :=
  tensorMap [left, right, model, error, ε] =>
    letTensor dot : R0 := ∑ᵀ over [left[i] as u, right[i] as v] => u * v;
    letTensor margin : R0 := ∑ᵀ over [dot, model, error, ε] => error - |dot - model| + ε;
    yieldTensors [margin]

/-- The exact moment of the time polynomial carries the volume factor. Its
uniform pointwise error is charged with the same factor. -/
def pairBudget : TensorMap [R0, R0, R0, R0, R0, R0] [R0] :=
  tensorMap [radius, moment, target, error, bound, ε] =>
    letTensor margin : R0 := ∑ᵀ over [radius, moment, target, error, bound, ε] =>
      bound - |ballVolume radius * moment - target| - ballVolume radius * error + ε;
    yieldTensors [margin]

/-- Outside the matching sphere the field is tested against inverse-square decay. -/
def tailResidual : TensorMap [Vec 3, R0, R0, R0, R0] [R0] :=
  tensorMap [field, normY, radius, height, ε] =>
    letTensor normSq : R0 := ∑ᵀ over [field[i] as u] => u ^ 2;
    letTensor margin : R0 := ∑ᵀ over [normSq, normY, radius, height, ε] =>
      height * (radius / normY)^2 - Expr.sqrt normSq + ε;
    yieldTensors [margin]

/-- The unit time interval has length one. The exterior spatial charge is the
inverse-square continuation integrated in three dimensions at exponent two. -/
def tailBudget : TensorMap [R0, R0, R0, R0] [R0, R0, R0] :=
  tensorMap [radius, height, bound, ε] =>
    letTensor heightSign : R0 := ∑ᵀ over [height, ε] => height + ε;
    letTensor boundSign : R0 := ∑ᵀ over [bound, ε] => bound + ε;
    letTensor margin : R0 := ∑ᵀ over [radius, height, bound, ε] =>
      bound ^ 2 - 4 * Expr.pi * (height ^ 2 * radius ^ 3) + ε;
    yieldTensors [heightSign, boundSign, margin]

end AlpogeBuckmaster.Translation.OffsetEnclosure
