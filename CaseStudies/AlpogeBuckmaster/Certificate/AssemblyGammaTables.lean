import Certificate.ComplexNode

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open NumericalCertificates RealNode

/-- Gamma rows share the assembly's finite mode axis. -/
structure GammaTable (m k : ℕ) where
  active : Tensor ⟨.int, [m]⟩
  weight : Tensor (Vec m)
  gram : Tensor ⟨.complex, [m, k+k, k+k]⟩

end AlpogeBuckmaster.Translation.AssemblyGamma
