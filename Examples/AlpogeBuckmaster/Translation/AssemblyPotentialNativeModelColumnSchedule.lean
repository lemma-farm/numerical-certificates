import Translation.AssemblyPotentialNativeCouplingColumnSchedule
import Translation.AssemblyPotentialNativeLocalColumnSchedule
import Translation.AssemblyRowFunctionalNativeBandDegree
import Translation.AssemblyRowFunctionalNativeBandViews
import Translation.AssemblyRowFunctionalNativeRowSource

namespace AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram

open NumericalCertificates RealNode ComplexNode
open Breakdown.CertCell CellCalculus CellCalculusRecord
open AssemblyGamma AssemblyRows.NativeBand
open InstanceData.Reduction (Layout)
open InstanceData.Reduction.Native (Sources InputLayout rowModelInput rowModelInput_at)
open TreeCandidate.Program (read)
open private modelDegree from Translation.AssemblyRowFunctionalNativeBandDegree
noncomputable section
set_option maxRecDepth 2200
set_option maxHeartbeats 1400000

variable {n width c e m : ℕ} {P : TensorTy}

def nativeCouplingDegree (s : Layout n width c e m) (K : Fin n) : ℕ :=
  modelDegree s.model K

variable (s : Layout n width c e m) (a : Sources s P)

private def modelFactor (K : Fin n) (f : InstanceModel.Field) (α : ℤ × ℤ) (i j : Fin 3) :
    Column P (nativeCouplingDegree s K) :=
  referenceColumn (modelCoefficientTerm s.model (rowModelInput s a) K f α (3 * i.val + j.val) _)
    ((a.cells.forReduction s a.reduction).toLayout.endpoints K)

def nativeModelColumn (K : Fin n) (α : ℤ × ℤ) (i j : Fin 12) :
    Column P (nativeCouplingDegree s K) :=
  couplingColumn (modelFactor s a K .strain α) (modelFactor s a K .vorticityGrad α) i j

section Leaf
variable {shift : RowShift.Layout n} {k : ℕ} (l : FiniteLayout P shift k)

def nativeLocalDegree (K : Fin n) : ℕ :=
  (Finset.univ : Finset ↥(shift.mesh.cells K).resolved).sup fun ι =>
    max (l.leafField K ι).dr (l.leafField K ι).dz

def nativeLocalColumn (K : Fin n) (ι : (shift.mesh.cells K).resolved) (i j : Fin 12) :
    Column P (nativeLocalDegree l K) :=
  padColumn (localColumn (l.leafField K ι) i j) (nativeLocalDegree l K)

end Leaf

end
end AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram
