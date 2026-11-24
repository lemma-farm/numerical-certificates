import Translation.AssemblyCellCouplingStatic

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open NumericalCertificates RealNode ComplexNode
open TreeCandidate.Packed (realVector)
noncomputable section

/-- Read the cell header used by the coupling decoder. -/
def localStrictInputs (data : TensorMap [P] [CVec width]) (offset : ℕ) :
    TensorMap [P] [Vec 12] :=
  data.pipeMaps (realVector offset)

end
end AlpogeBuckmaster.Translation.AssemblyPotential
