import Translation.AssemblyPotentialNativeMomentDensityProgram
import Translation.AssemblyPotentialNativeMomentViews
import Translation.AssemblyPotentialNativeProfileMatrices

namespace AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram

open NumericalCertificates Breakdown.CertCell CellCalculus Assembly
open AssemblyCellBlocks.Packed CellCalculusRecord
open private staticMode from Translation.AssemblyPotentialNativeMomentViews
noncomputable section
set_option maxRecDepth 2200
set_option maxHeartbeats 900000

variable {shift : RowShift.Layout n} {l : FiniteLayout P shift k} {p : CellPlan n}
    {a : p.Inputs P l.rowCount k} (o : DensityOperands l)
    (w : Tensor P) (D : CellLayerData k U e m₀) (same : l.toLayout.mesh w = D.mesh)

local notation "D₀" => l.withCharges w D same
local notation "L₀" => p.axes l w D same
local notation "Q₀" => AssemblyCouplingPacked.decode (a.couplingLayout l w D same) w
local notation "idx" K => Fin.cast (Eq.symm (congrArg CellMesh.count same)) K

/-- These identities express that each compiled operand reads the original
volume basis, model or leaf table at the same coefficient address. -/
structure DensityOperands.Matches : Prop where
  profile : ∀ K ι j x upper,
    columnPoly (o.profile (idx K) upper (staticMode l w D same K ι) j ((L₀).var K x)) w =
      if upper then upperProfilePoly Q₀ K ι j x else bandProfilePoly Q₀ K ι j x
  coupling : ∀ K α j i,
    columnPoly (o.coupling (idx K) α j i) w = couplingPoly D₀ K α j i
  localMatrix : ∀ K ι j i,
    columnPoly (o.localMatrix (idx K) (staticMode l w D same K ι) j i) w =
      nativeLocalMatrixPoly l w D same K ι.val j i

end
end AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram
