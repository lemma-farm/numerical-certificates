import Translation.AssemblyEliminationTopProgram
import Translation.AssemblyGammaNativeTensor

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates ComplexNode TreeCandidate.Program CellPolynomials AssemblyElimination Matrix
open Breakdown.CertCell CellCalculus CellCalculusRecord Assembly
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open private topWeight cellTopWeight from Translation.AssemblyEliminationTop
noncomputable section

set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 1400000

set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh
  CellCalculusLayout.layout CellCalculusLayout.modeLayout CellMesh.decodeMesh
  FiniteLayout.withCharges FiniteLayout.decodeWithPins FiniteLayout.fields FiniteLayout.decode
  CellCalculusRecord.withPinProfiles CellCalculusRecord.Fields.toPaper
  CellCalculusRecord.Layout.layouts CellCalculusLayout.modeLayouts
private def topSlot (Q : ℕ) (b : Fin 3) (x z : ℕ) : Option (ℕ × Bool) :=
  if b = 0 ∧ Q ≤ x + 1 then some (Q,true)
  else if b = 2 ∧ x + 1 ≤ Q ∧ Q ≤ z + 1 then some (Q,false)
  else none

private def datumTop (L : CellLayout) (a : L.Datum) : Option (ℕ × Bool) :=
  match a with
  | .inl (_,_,b,x,z) => topSlot L.degCoef b x.val z.val
  | .inr _ => none

private def nativeTopSlot {s : RowShift.Layout n} (l : FiniteLayout P s k) (K : Fin n) (d : Native s l.ports k K) :
    Option (Label × (ℕ × Bool)) :=
  match d with
  | .inl (.inl ⟨ι,a⟩) => (datumTop (CellCalculusLayout.layout s (fun _ => 0) K ι.val) a).map ((ι.val, ·))
  | _ => none

def CellPlan.topView {s : RowShift.Layout n} (l : FiniteLayout P s k)
    (p : CellPlan n) (v : p.Inputs P l.rowCount k) (K : Fin n) : Values P (CMat (l.rowCount K) (l.rowCount K)) :=
  matrixEntries fun i j =>
    if i = j then
      match nativeTopSlot l K ((l.cellRow K).symm i) with
      | some (ι,Q,radial) => topChargeView p v (l.toLayout.endpoints K) K ι Q radial
      | none => AssemblyGamma.NativeTensor.zero
    else AssemblyGamma.NativeTensor.zero

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
