import Translation.AssemblyPotentialNativeMomentCoefficientSchedule
import Translation.AssemblyEliminationBandProjection
import Translation.CellReductionCoverCertificate

namespace AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus CellCalculusRecord Assembly
open AssemblyGamma AssemblyCellBlocks AssemblyCellBlocks.Packed
open AssemblyRows (WeakMargins cellActuatorModel)
open AssemblyRows.NativeBand (tableCoeff)
open CellReduction (SharedRows)
open private coeff3 from Translation.AssemblyPotentialNativeMoments
noncomputable section
set_option maxRecDepth 2300
set_option maxHeartbeats 1400000

variable {shift : RowShift.Layout n} {l : FiniteLayout P shift k} {p : CellPlan n}
    {a : p.Inputs P l.rowCount k} (o : DensityOperands l)

def DensityOperands.sourceColumn (K : Fin n) (ι : ℤ × ℤ) (j : Fin 12) (x : Fin (l.rowCount K)) :
    Column P (o.couplingDegree K + o.profileDegree K) :=
  sumColumns fun b : (shift.mesh.cells K).resolved => sumColumns fun i : Fin 12 =>
    mulColumns (o.coupling K (ι - b.val) j i) (o.profile K true b i x)

def DensityOperands.portFieldDegree (K : Fin n) : ℕ :=
  max (o.couplingDegree K) (o.localDegree K) + o.profileDegree K

def DensityOperands.portFieldColumn (K : Fin n) (ι : (shift.mesh.cells K).resolved)
    (j : Fin 12) (x : Fin (l.rowCount K)) : Column P (o.portFieldDegree K) :=
  let source := padColumn (o.sourceColumn K ι.val j x) _
  let localPart := sumColumns fun i : Fin 12 =>
    mulColumns (o.localMatrix K ι j i) (o.profile K true ι i x)
  addColumns source (padColumn localPart _)

private def candidatePortColumn (m : PotentialMomentLayout l a) (K : Fin n)
    (ι : (shift.mesh.cells K).resolved) (j : Fin 12) (x : Fin (l.rowCount K)) :
    Column P (m.portDegree K) :=
  NativeTensor.tabulate fun r => NativeTensor.entry (m.port K ι j) (coeff3 x (r 0) (r 1))

private def pairCertificate (f : Column P d) (g : Column P e) : Certificate P [R0] where
  premise := ⟨[[]], .ret (.cons (.next .here) .nil)⟩
  conclusion := ((List.finRange (max d e + 1)).flatMap fun i =>
    (List.finRange (max d e + 1)).map fun j =>
      (columnEqualityTest (padColumn f (max d e)) (padColumn g (max d e)) i j).conclusion
    ).foldr Region.inter ⟨[], .ret .nil⟩

def portFieldRows (m : PotentialMomentLayout l a) : SharedRows P :=
  (List.finRange n).flatMap fun K =>
  (Finset.univ : Finset ↥(shift.mesh.cells K).resolved).toList.flatMap fun ι =>
  (List.finRange 12).flatMap fun j =>
  (List.finRange (l.rowCount K)).map fun x =>
    ⟨_, pairCertificate (o.portFieldColumn K ι j x) (candidatePortColumn m K ι j x)⟩

private def candidateSourceColumn (K : Fin n) (ι : ℤ × ℤ) (j : Fin 12) (x : Fin (l.rowCount K)) :
    Column P (p.degree K) :=
  referenceColumn (p.bandSourceView a K .potential ι x j) (l.toLayout.endpoints K)

def sourceFieldRows : SharedRows P :=
  (List.finRange n).flatMap fun K =>
  ((shift.mesh.cells K).band.attach).toList.flatMap fun ι =>
  (List.finRange 12).flatMap fun j =>
  (List.finRange (l.rowCount K)).map fun x =>
    ⟨_, pairCertificate (candidateSourceColumn (a := a) K ι.val j x) (o.sourceColumn K ι.val j x)⟩

end
end AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram
