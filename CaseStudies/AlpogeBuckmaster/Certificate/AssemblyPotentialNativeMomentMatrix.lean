import Certificate.AssemblyPotentialNativeNormal

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open NumericalCertificates RealNode ComplexNode
open private physicalMoment from Certificate.EnergyLeafLowSlots

/-- Integrate a physical polynomial coefficient matrix over the rectangle
specified by the four walls. -/
def momentMatrixProgram (n d : ℕ) : TensorMap (AssemblyGamma.PolyColumns n n d :: Walls) [CMat n n] :=
  tensorMap [f,rl,rh,zl,zh] =>
    letTensor out : CMat n n := ∑ᵀ (i,j) over [f[i,j,a,b] as c,rl,rh,zl,zh] =>
      c * Expr.toComplex (physicalMoment rl rh a * physicalMoment zl zh b);
    yieldTensors [out]

end AlpogeBuckmaster.Translation.AssemblyPotential
