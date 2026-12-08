import Translation.InstanceDataReduction

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open private mesh_eq walls_read from Translation.LinkedPotentials
open private withQuad from Translation.ReductionAdjoint
noncomputable section

/-- Query the original row candidate's wall table in the packed reduction. -/
def wallData (s : Layout n width c nE nM) (w : Tensor (Data s)) : Tensor (CellMesh.Data n) :=
  PotentialEntry.read (LinkedPotentials.walls s.base.base) (potentialData s w)

/-- The polynomial and cell checks use the boxes installed by the row decoder. -/
theorem decodedMesh_eq (s : Layout n width c nE nM) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) (Fin c) nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) :
    (decodedData s w reps D count B).mesh = CellMesh.decodeMesh (rowLayout s).rowShift.rows.mesh (wallData s w) := by
  let r := root s w
  let b := ReductionAdjoint.baseData s.base r
  let A := ReductionAdjoint.ambientData s.base r (ambient s w D count)
  let F := FrozenEnclosureCandidate.withModel s.base.base.base (FrozenEnclosureCandidate.shiftTable s.base.base b) A
  let Q := FrozenEnclosureCandidate.withModelNumbers s.base.base b (withQuad s.base r B)
  exact mesh_eq s.base.base (potentialData s w) reps F count Q

/-- The same wall values also occur at the beginning of the original row
candidate. -/
theorem wallData_eq (s : Layout n width c nE nM) (w : Tensor (Data s)) :
    let row := LinkedPotentials.rowCandidate s.base.base.base (ReductionAdjoint.reductionData s.base (root s w))
    wallData s w = RowFamily.meshData (rowLayout s).rowShift.rows
      (RowShift.rowData (rowLayout s).rowShift (RowActuators.rowData (rowLayout s) row)) := by
  intro row
  let ls := s.base.base
  exact (walls_read ls (potentialData s w)).trans (RowActuators.walls_eq (rowLayout s) row)

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction
