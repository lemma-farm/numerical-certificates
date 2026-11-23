import Certificate.Frame

namespace AlpogeBuckmaster.Translation.CreditPatch
open NumericalCertificates RealNode

/-- Test symmetry with positive slack and strict positivity on unit vectors. -/
def testFormResiduals (tests : Nat) :
    TensorMap [Mat tests tests, Vec tests, R0] [Mat tests tests, R0] :=
  tensorMap [A, x, ε] =>
    letTensor symmetry : Mat tests tests :=
      ∑ᵀ (i,j) over [A[i,j] as a, A[j,i] as b, ε] => ε - |a - b|;
    letTensor square : R0 := ∑ᵀ over [x[i]] => x^2;
    letTensor quadratic : R0 := ∑ᵀ over [x[i] as u, A[i,j] as a, x[j] as v] => u * a * v;
    letTensor positive : R0 := ∑ᵀ over [quadratic, square] => quadratic + |1 - square|;
    yieldTensors [symmetry, positive]

/-- The supplied inverse is checked against the same test-form matrix. -/
def inverseResiduals (tests : Nat) : TensorMap [Mat tests tests, Mat tests tests, R0] [R0] :=
  tensorMap [A, B, ε] =>
    letTensor product : Mat tests tests := Frame.product A B;
    letTensor error : R0 := Frame.errorSq product;
    letTensor inverse : R0 := ∑ᵀ over [ε, error] => ε - error;
    yieldTensors [inverse]

end AlpogeBuckmaster.Translation.CreditPatch
