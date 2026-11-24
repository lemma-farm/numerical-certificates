import Translation.AssemblyPotentialNativeProfileProgram
import Certificate.CellLeafData

namespace AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus CellCalculusRecord
open AssemblyGamma AssemblyRows
open AssemblyRows.NativeBand (tableCoeff)
noncomputable section

def localColumn (f : CellLeaf.ModeField P) (i j : Fin 12) :
    Column P (max f.dr f.dz) :=
  NativeTensor.tabulate fun p =>
    if hr : (p 0).val < f.dr + 1 then
      if hz : (p 1).val < f.dz + 1 then
        NativeTensor.entry f.coefficients (EnergyLeaf.localCoeffCoord i j ⟨(p 0).val,hr⟩ ⟨(p 1).val,hz⟩)
      else rowRealMap (CellReductionCredit.constant 0)
    else rowRealMap (CellReductionCredit.constant 0)


end
end AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram
