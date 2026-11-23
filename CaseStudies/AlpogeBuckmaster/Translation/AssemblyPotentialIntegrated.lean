import Translation.AssemblyPotentialKept
import Translation.AssemblyPotentialPort

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open Breakdown Breakdown.CertCell Assembly CellCalculus
noncomputable section
variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}
variable {A : AssemblyEntry D R} {P : CouplingEntries D R}
variable {S : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop}

/-- The actual kept and port margins are recovered from the checked polynomial
densities and the finite projection normal equations. -/
theorem entryConditions_of_polynomial_checks {creditLabel : Fin R.creditCount → ℤ × ℤ}
    {kept : KeptPolys P} {port : PortPolys D R} {degree : Fin D.mesh.count → ℕ}
    (checked : Checks A P creditLabel ⟨keptResidual A P kept, portResidual P port⟩)
    (can : Canonical P) (model : InstanceModel.ModelFacts D)
    (keptCheck : KeptChecks P S kept) (portCheck : PortChecks P port)
    (fields : ∀ K, AssemblyElimination.BandFields (CellVars D R K) (A.blocks K).rowCount (degree K))
    (fieldMatch : ∀ K, (fields K).Matches (B := A.blocks K) (D.mesh.box K) (D.mesh.band K))
    (credit : ∀ j, Bridge.IsCreditPatch (R.creditPatch j)) :
    PotentialEntryConditions D R A P S := by
  intro mesh
  have replay : MomentReplay A P S ⟨keptResidual A P kept, portResidual P port⟩ :=
    ⟨keptResidual_eval keptCheck mesh, fun K x _ => portResidual_eval portCheck mesh K x⟩
  exact entryConditions_of_checks A P S checked can model replay fields fieldMatch credit mesh

end
end AlpogeBuckmaster.Translation.AssemblyPotential
