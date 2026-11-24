import Translation.CellReductionEntryLayout
import Translation.AssemblyPotentialNativeBudgetSchedule
import Translation.AssemblyPotentialNativeMomentDensitySchedule
import Translation.AssemblyPotentialNativeMomentPortFieldSchedule
import Translation.AssemblyPotentialNativeMomentProgram

namespace AlpogeBuckmaster.Translation.CellReduction

open NumericalCertificates Breakdown.CertCell
open InstanceData.Reduction (Layout rowLayout)
open InstanceData.Reduction.Native
open CellCalculusRecord (FiniteLayout)
open CellCalculusRecord.FiniteLayout (basisDegree)
open AssemblyPotential AssemblyPotential.ProfileProgram
open TreeCandidate.Program (Values read)
noncomputable section

namespace EntryLayout

variable {s : Layout n width c e m} {a : Sources s P} {v : InputLayout s a}
    (l : EntryLayout s a v envelopeDegree)
    (radial height : ∀ K : Fin n,
      Values P (EnergyLeaf.BasisCoefficients (basisDegree (rowLayout s).rowShift K)))

/-- The fixed potential branch reuses the native scalar, coefficient and
range tables. Each certificate retains its own query variables. -/
def potentialRows : SharedRows P :=
  let o := nativeDensityOperands s a v radial height
  ((v).potentialBudgetRows s a l.creditLabel) ++
    ((l.moments.momentRows (v).rowPlan (v).treeInput l.query) ++
      ([⟨_,nativeDensityCertificate s a v radial height l.moments⟩] ++
        (portFieldRows o l.moments ++ sourceFieldRows (a := (v).assembly) o)))

end EntryLayout

end
end AlpogeBuckmaster.Translation.CellReduction
