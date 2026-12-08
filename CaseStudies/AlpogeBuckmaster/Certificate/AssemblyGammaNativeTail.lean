import Certificate.AssemblyGammaNativeMoments

namespace AlpogeBuckmaster.Translation.AssemblyGamma

open NumericalCertificates

/-- Pad both polynomial tables when taking the residual. Multiplication by the
radial coordinate shifts the first table by one radial degree. -/
def tailColumns (rows cols d e : ℕ) (timesRadius : Bool) :
    TensorMap [PolyColumns rows cols d, PolyColumns rows cols e]
      [PolyColumns rows cols (max (d+1) e)] :=
  let shift : ℤ := if timesRadius then 1 else 0
  tensorMap [F,G] =>
    letTensor tail : PolyColumns rows cols (max (d+1) e) :=
      -- Each term fixes the unused input at the selected column and exponent zero.
      ∑ᵀ (r,c,a,b) over [F[i,j,u,v] as f, G[k,l,x,y] as g] =>
        (δ[r,i]*δ[c,j]*δ[a,u+.integer shift]*δ[b,v]*f) *
            (δ[r,k]*δ[c,l]*δ[0,x]*δ[0,y]) -
          (δ[r,i]*δ[c,j]*δ[0,u]*δ[0,v]) *
            (δ[r,k]*δ[c,l]*δ[a,x]*δ[b,y]*g);
    yieldTensors [tail]

end AlpogeBuckmaster.Translation.AssemblyGamma
