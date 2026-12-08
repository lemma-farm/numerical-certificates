import Certificate.ComplexNode
import Certificate.EnergyLeafLowSlots
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open NumericalCertificates RealNode ComplexNode
open private conj from Certificate.ComplexNode
open private physicalMoment from Certificate.EnergyLeafLowSlots

abbrev PolyColumns (rows cols d : ℕ) : TensorTy := ⟨.complex,[rows,cols,d+1,d+1]⟩

/-- The output row indexes the conjugated column. The optional cylindrical
weight contributes one power of the physical radial coordinate. -/
def crossGram (rows cols d e : ℕ) (radial : Bool) :
    TensorMap [PolyColumns rows cols d,PolyColumns rows cols e,R0,R0,R0,R0] [CMat cols cols] :=
  tensorMap [f,g,rlo,rhi,zlo,zhi] =>
    letTensor H : CMat cols cols :=
      ∑ᵀ (i,j) over [f[s,j,a,b] as l,g[s,i,c,d] as r,rlo,rhi,zlo,zhi] =>
        l * conj r * Expr.toComplex
          (physicalMoment rlo rhi (a+c+.integer (if radial then 1 else 0)) *
            physicalMoment zlo zhi (b+d));
    yieldTensors [H]

/-- Pair each physical polynomial column with the monomials of the normal
equation test space. -/
def normalMoments (rows cols d e : ℕ) (radial : Bool) :
    TensorMap [PolyColumns rows cols d,R0,R0,R0,R0] [PolyColumns rows cols e] :=
  tensorMap [f,rlo,rhi,zlo,zhi] =>
    letTensor H : PolyColumns rows cols e :=
      ∑ᵀ (s,k,i,j) over [f[s,k,a,b] as v,rlo,rhi,zlo,zhi] =>
        v * Expr.toComplex
          (physicalMoment rlo rhi (a+i+.integer (if radial then 1 else 0)) *
            physicalMoment zlo zhi (b+j));
    yieldTensors [H]

end AlpogeBuckmaster.Translation.AssemblyGamma
