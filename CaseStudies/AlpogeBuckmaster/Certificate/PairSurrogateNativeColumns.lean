import Certificate.PairSurrogateNativeBudget

namespace AlpogeBuckmaster.Translation.PairSurrogate.Native

open NumericalCertificates RealNode ComplexNode

abbrev ProfileCoefficients (m k d : ℕ) : TensorTy :=
  ⟨.complex,[m,k+k,3,3,d+1,d+1]⟩

/-- Read the selected actuator and mode from the shared pairing table. -/
def targetSlice (m k d : ℕ) (mode : Fin m) (actuator : Fin (k+k)) :
    TensorMap [ProfileCoefficients m k d] [PolynomialCoefficients 9 d] :=
  tensorMap [profile] =>
    letTensor target : PolynomialCoefficients 9 d :=
      ∑ᵀ (j,a,b) over [profile[u,g,x,y,r,z] as c] =>
        δ[u, .integer mode.val] * δ[g, .integer actuator.val] *
          δ[j, 3*x+y] * δ[a,r] * δ[b,z] * c;
    yieldTensors [target]

def zeroEnvelope (e : ℕ) : TensorMap [P] [PolynomialCoefficients 1 e] :=
  tensorMap [_w] =>
    letTensor c : PolynomialCoefficients 1 e := ∑ᵀ (i,j,k) over [] => 0;
    yieldTensors [c]

def vectorEntry (n : ℕ) (i : Fin n) : TensorMap [Vec n] [R0] :=
  tensorMap [v] =>
    letTensor out : R0 := ∑ᵀ over [v[j] as x] => δ[j, .integer i.val] * x;
    yieldTensors [out]

def zeroScalar : TensorMap [P] [R0] :=
  tensorMap [_w] =>
    letTensor z : R0 := ∑ᵀ over [] => 0;
    yieldTensors [z]

end AlpogeBuckmaster.Translation.PairSurrogate.Native
