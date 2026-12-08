import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.AssemblyRows
open NumericalCertificates RealNode

/-- Each assembly row matches exactly one tested index, and each tested index
has exactly one assembly row. Keys encode the full (label, test) tuple. -/
def ownership (rows tests : ℕ) :
    TensorMap [Flags rows, Flags tests, R0] [Vec rows, Vec tests] :=
  tensorMap [rowKey, testKey, ε] =>
    letTensor rowCounts : Vec rows :=
      ∑ᵀ (i) over [rowKey[i] as a, testKey[t] as b] => δ[a, b];
    letTensor testCounts : Vec tests :=
      ∑ᵀ (t) over [rowKey[i] as a, testKey[t] as b] => δ[a, b];
    letTensor rowCheck : Vec rows := ∑ᵀ (i) over [rowCounts[i] as n, ε] => ε - (n - 1)^2;
    letTensor testCheck : Vec tests := ∑ᵀ (t) over [testCounts[t] as n, ε] => ε - (n - 1)^2;
    yieldTensors [rowCheck, testCheck]

end AlpogeBuckmaster.Translation.AssemblyRows
