import Translation.AssemblyPotentialNativeMomentDensitySchedule
import Translation.AssemblyPotentialNativeMomentDensityReplay
import Translation.AssemblyPotentialNativeProfilePullback
import Translation.AssemblyPotentialNativeModelColumn
import Translation.InstanceDataReductionNativeRows
import Translation.AssemblyPotentialNativeLocalInstalled

namespace AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram

open NumericalCertificates RealNode TreeCandidate.Program
open Breakdown.CertCell Assembly CellCalculus
open CellCalculusRecord AssemblyCellBlocks.Packed
open CellCalculusRecord.FiniteLayout (basisDegree)
open private staticMode from Translation.AssemblyPotentialNativeMomentViews
open InstanceData.Reduction (rowLayout)
open InstanceData.Reduction.Native (Sources InputLayout rowModelInput)
noncomputable section
set_option hygiene false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2400

variable {n width c e m : ℕ}
variable (s : InstanceData.Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
    (radial height : ∀ K : Fin n, Values P (EnergyLeaf.BasisCoefficients (basisDegree (rowLayout s).rowShift K)))

local notation "l" => a.cells.forReduction s a.reduction

variable (w : Tensor P)
local notation "D" => v.layerSource s a w
local notation "same" => v.sameMesh s a w
local notation "R" => (l).decodeWithPins w D same
local notation "Q" => AssemblyCouplingPacked.decode (v.assembly.couplingLayout l w D same) w
local notation "idx" K => Fin.cast (Eq.symm (congrArg CellMesh.count same)) K

theorem nativeDensityOperands_matches
    (basis : ∀ K : Fin (D).mesh.count,
      (⟨read (radial (idx K)) w, read (height (idx K)) w⟩ : EnergyLeaf.BasisTables _).Matches ((R).layouts K).bases) :
    (nativeDensityOperands s a v radial height).Matches (a := v.assembly) w D same where
  profile K ι j x upper :=
    projectedProfileColumn_poly l v.assembly w D same K upper ι j x
      (radial (idx K)) (height (idx K)) (basis K)
  coupling K α j i := nativeModelColumn_poly s a v w K α j i
  localMatrix K ι j i := nativeLocalColumn_poly l w D same K (staticMode l w D same K ι) j i

variable (moments : PotentialMomentLayout (a.cells.forReduction s a.reduction) v.assembly)

local notation "operand" => AssemblyPotential.Packed.staticLocalOperands l v.assembly s.model (rowModelInput s a)

attribute [local irreducible] InstanceData.Reduction.certificate in
/-- Extract the kept-density coefficient replay on the native tuple. -/
theorem nativeDensityChecks_of_pass
    (pass : (nativeDensityCertificate s a v radial height moments).witness)
    (parent : pass.val = w) (reduction : (InstanceData.Reduction.certificate s).witness)
    (reductionAt : reduction.val = a.data w)
    (axis : ∀ K : Fin (D).mesh.count, ((rowLayout s).rowShift.mesh.cells (idx K)).axis =
      decide (((D).mesh.box K).r₁ = 0))
    (maps : (nativeDensityOperands s a v radial height).Matches (a := v.assembly) w D same) :
    ∀ (K : Fin (D).mesh.count) (term : KeptTerm Q K)
      (i j : CellVars ((l).withCharges w D same) R K), CoefficientChecks
      (keptColumns Q (fun K ι => nativeLocalMatrixPoly l w D same K ι.val) K term i j)
      ((moments.views w D same).keptPolys w K term i j) := by
  let A := AssemblyCellBlocks.decodeAssembly (v.cellPlan.axes l w D same)
    (v.assembly.blockTables l w D same) (AssemblyRows.cellActuatorModel ((l).withCharges w D same))
  exact densityCoefficients_of_pass moments (nativeDensityOperands s a v radial height) operand
    w D same A (v.potentialOperands_match s a w reduction reductionAt)
    axis maps pass parent

end
end AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram
