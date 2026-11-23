import Certificate.ComplexNode

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode

/-- The same norm row serves every complex velocity, gradient, curl and
gradient-of-curl mode tensor once its entries are flattened. -/
def amplitudeRows (n : ℕ) : TensorMap [CVec n,R0,R0] [R0] :=
  tensorMap [v,b,ε] =>
    letTensor sq : R0 := ∑ᵀ over [v[i] as z] => z.re^2+z.im^2;
    letTensor margin : R0 := ∑ᵀ over [sq,b,ε] => b-Expr.sqrt sq+ε;
    yieldTensors [margin]

def amplitudeCheck (n : ℕ) (args : TensorMap (P :: T) [CVec n,R0,R0]) : Region P T :=
  ⟨[[]],args.pipeMaps (amplitudeRows n)⟩

/-- Sum the indexed weight values or gradient magnitudes at one point. -/
def sumRows (n : ℕ) : TensorMap [Vec n,R0,R0] [R0] :=
  tensorMap [v,b,ε] =>
    letTensor total : R0 := ∑ᵀ over [v[i]] => v;
    letTensor margin : R0 := ∑ᵀ over [total,b,ε] => b-total+ε;
    yieldTensors [margin]

def sumCheck (n : ℕ) (args : TensorMap (P :: T) [Vec n,R0,R0]) : Region P T :=
  ⟨[[]],args.pipeMaps (sumRows n)⟩

end AlpogeBuckmaster.Translation.WeightEnclosure
