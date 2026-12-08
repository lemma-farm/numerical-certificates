import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.WeightEnclosure

open NumericalCertificates RealNode

/-- Euclidean norm of the three Cartesian gradient entries. -/
def gradientNormRows : TensorMap [Vec 3] [R0] :=
  tensorMap [g] =>
    letTensor sq : R0 := ∑ᵀ over [g[i]] => g ^ 2;
    letTensor norm : R0 := ∑ᵀ over [sq] => Expr.sqrt sq;
    yieldTensors [norm]

/-- Hessian norm at a meridional point, with inputs ordered `xx, xz, yy, zz`. -/
def axialHessianNormRows : TensorMap [R0, R0, R0, R0] [R0] :=
  tensorMap [a, b, c, d] =>
    letTensor gap : R0 := ∑ᵀ over [a,b,d] => Expr.sqrt ((a - d) ^ 2 + 4 * b ^ 2);
    letTensor pos : R0 := ∑ᵀ over [a,d,gap] => |(a + d + gap) / 2|;
    letTensor neg : R0 := ∑ᵀ over [a,d,gap] => |(a + d - gap) / 2|;
    letTensor block : R0 := ∑ᵀ over [pos,neg] => (pos + neg + |pos - neg|) / 2;
    letTensor transverse : R0 := ∑ᵀ over [c] => |c|;
    letTensor norm : R0 := ∑ᵀ over [transverse,block] =>
      (transverse + block + |transverse - block|) / 2;
    yieldTensors [norm]

end AlpogeBuckmaster.Translation.WeightEnclosure
