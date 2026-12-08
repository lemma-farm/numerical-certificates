import Translation.AssemblyPotentialCover
import Translation.AssemblyCellCouplingStatic
import Translation.AssemblyGammaNativeCertificate
import Translation.AssemblyGammaNativeTensor

namespace AlpogeBuckmaster.Translation.AssemblyPotential.Packed
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell CellCalculus Assembly
open AssemblyCellBlocks AssemblyCellBlocks.Packed CellCalculusRecord
open AssemblyGamma.NativeCertificate (Tests vanish)
open AssemblyGamma.NativeTensor (entry tabulate)
open TreeCandidate.Program (Values)
open TreeCandidate.Packed (complexMatrix)
open private skeletonRow from Translation.CellCalculusRecordCore
noncomputable section

variable {shift : RowShift.Layout n} {p : CellPlan n} (l : FiniteLayout P shift k)
    (v : p.Inputs P l.rowCount k)

private def projectionMode (K : Fin n) (a : Native shift l.ports k K) : Option (ℤ × ℤ) :=
  match a with
  | .inl (.inl d) =>
    if isPressureDatum (CellCalculusLayout.layout shift (skeletonRow shift) K d.1.val) d.2
    then none else some d.1.val
  | _ => none

private def projectionMask (K : Fin n) (i j : Fin (l.rowCount K)) : Bool :=
  let a := projectionMode l K ((l.cellRow K).symm i)
  let b := projectionMode l K ((l.cellRow K).symm j)
  decide (a = b) && a.isSome

private def projectionMatrix (K : Fin n) : Values P (CMat (l.rowCount K) (l.rowCount K)) :=
  (v.coupling K).pipeMaps (complexMatrix 0)

private def offProjection (K : Fin n) : Values P (CMat (l.rowCount K) (l.rowCount K)) :=
  tabulate fun o => if projectionMask l K (o 0) (o 1) then AssemblyGamma.NativeTensor.zero
    else entry (projectionMatrix l v K) o

def coverProjectionRegion (K : Fin n) : Region P (Tests 0) := vanish (offProjection l v K)

end
end AlpogeBuckmaster.Translation.AssemblyPotential.Packed
