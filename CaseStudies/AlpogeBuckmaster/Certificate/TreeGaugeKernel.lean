import Certificate.ComplexNode

namespace AlpogeBuckmaster.Translation.TreeGauge
open NumericalCertificates RealNode ComplexNode

def complexProduct (m n p : Nat) : TensorMap [CMat m n, CMat n p] [CMat m p] :=
  tensorMap [left, right] =>
    letTensor product : CMat m p :=
      ∑ᵀ (i,j) over [left[i,k] as a, right[k,j] as b] => a * b;
    yieldTensors [product]

def adjoint (n : Nat) : TensorMap [CMat n n] [CMat n n] :=
  tensorMap [matrix] =>
    letTensor transpose : CMat n n :=
      ∑ᵀ (i,j) over [matrix[j,i] as z] => Expr.pair z.re (-z.im);
    yieldTensors [transpose]

private def normSq (z : Expr V .complex) : Expr V .real := z.re * z.re + z.im * z.im

/-- Kernel and credit entries must vanish exactly. -/
def zeroEntries (m n : Nat) : TensorMap [CMat m n, R0] [Mat m n] :=
  tensorMap [matrix, ε] =>
    letTensor residual : Mat m n :=
      ∑ᵀ (i,j) over [matrix[i,j] as z, ε] => ε - normSq z;
    yieldTensors [residual]

/-- The conjugate input is the same direction table indexed by the conjugate class. -/
def partDirections (slaved classes : Nat) :
    TensorMap [Flags slaved, CMat slaved classes, CMat slaved classes] [CMat slaved classes] :=
  tensorMap [imag, direction, conjugate] =>
    letTensor part : CMat slaved classes :=
      ∑ᵀ (i,c) over [imag[i] as flag, direction[i,c] as z, conjugate[i,c] as w] =>
        let realPart := Expr.toComplex (indexEq flag 0);
        realPart * ((z + w) / 2) + (1 - realPart) * ((z - w) / (2 * Expr.pair 0 1));
    yieldTensors [part]

/-- A nonzero flag omits the row from transport. -/
def transportResidual (m n : Nat) : TensorMap [Flags m, CMat m n, CMat m n, R0] [Mat m n] :=
  tensorMap [deleted, direction, product, ε] =>
    letTensor residual : Mat m n :=
      ∑ᵀ (i,c) over [deleted[i] as flag, direction[i,c] as z, product[i,c] as w, ε] =>
        ε - indexEq flag 0 * normSq (z - w);
    yieldTensors [residual]

end AlpogeBuckmaster.Translation.TreeGauge
