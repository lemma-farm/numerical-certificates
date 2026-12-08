import Certificate.AssemblyGammaNativeMoments
import Certificate.PairSurrogateNativeColumns

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open NumericalCertificates

/-- Select one label and retain every actuator and pin column, flattening the
three-by-three tensor component index in row-major order. -/
def profileColumns (m k d : ℕ) (label : Fin m) :
    TensorMap [PairSurrogate.Native.ProfileCoefficients m k d] [PolyColumns 9 (k+k) d] :=
  tensorMap [f] =>
    letTensor p : PolyColumns 9 (k+k) d := ∑ᵀ (c,g,i,j) over [f[l,h,a,b,s,t] as z] =>
      δ[l,.integer label.val] * δ[h,g] * δ[c,3*a+b] * δ[i,s] * δ[j,t] * z;
    yieldTensors [p]

end AlpogeBuckmaster.Translation.AssemblyGamma
