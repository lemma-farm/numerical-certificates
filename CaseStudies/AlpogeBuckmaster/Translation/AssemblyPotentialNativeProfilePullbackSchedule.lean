import Translation.AssemblyPotentialNativeProfileLowSchedule
import Translation.AssemblyPotentialNativeProfileProgram
import Translation.AssemblyCellCouplingStatic

namespace AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly CellCalculusRecord
open AssemblyCellBlocks.Packed AssemblyGamma AssemblyRows
open CellReductionCredit (constant constant_eval)
open CellCalculusRecord.FiniteLayout (basisDegree)
open TreeCandidate.Packed (complexMatrix)
noncomputable section
set_option maxRecDepth 2200
set_option maxHeartbeats 1200000
set_option hygiene false

variable {n k : ℕ} {P : TensorTy} {shift : RowShift.Layout n}
  (l : FiniteLayout P shift k) {p : CellPlan n} (a : p.Inputs P l.rowCount k)

def bandProjectionView (K : Fin n) : Values P (CMat (l.rowCount K) (l.rowCount K)) :=
  (a.coupling K).pipeMaps (complexMatrix 0)

private def identityView (P : TensorTy) (n : ℕ) : Values P (CMat n n) :=
  NativeTensor.tabulate fun o : Coord [n,n] =>
    rowRealMap (constant (if (o 0).val = (o 1).val then 1 else 0))

/-- Both low-profile blocks use the projection tensor already read by the
potential decoder. The upper block uses its complement. -/
def profileProjectionView (upper : Bool) (K : Fin n) :
    Values P (CMat (l.rowCount K) (l.rowCount K)) :=
  let band := bandProjectionView l a K
  if upper then ((identityView P (l.rowCount K)).pairMaps band).pipeMaps (NativeTensor.combine true)
  else band

def projectedProfileColumn (upper : Bool) (K : Fin n) (ι : ℤ × ℤ) (j : Fin 12)
    (x : Fin (l.rowCount K)) (radial height : Basis P (basisDegree shift K)) :
    Column P (basisDegree shift K) :=
  sumColumns fun u : Fin (l.rowCount K) =>
    scaleColumn (NativeTensor.entry (profileProjectionView l a upper K) (pairCoord u x))
      (lowProfileColumn l K ι j u radial height)


end
end AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram
