import Translation.InstanceDataReductionMesh
import Translation.CellCalculusLayout

namespace AlpogeBuckmaster.Translation.CellCalculusRecord
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open private read_walls_path from Translation.LinkedPotentials

noncomputable section

private def linkedRowInput (s : LinkedPotentials.Layout n) :
    TensorMap [LinkedPotentials.Data s] [RowShift.Data s.base.base.base.rowShift] :=
  let b := s.base
  let reduction : TensorMap [LinkedPotentials.Data s] [ReductionCandidate.Data b] :=
    AppendBlock.prefixMap (LinkedPotentials.width s) s.extraWidth
  let reference : TensorMap [ReductionCandidate.Data b] [ReferenceInstantiation.Data b] :=
    AppendBlock.prefixMap (ReductionCandidate.width b) (ReductionCandidate.linksWidth b)
  let instantiation : TensorMap [ReferenceInstantiation.Data b] [InstantiationCandidate.Data b] :=
    ReferenceInstantiation.baseInput b
  let adjoint : TensorMap [InstantiationCandidate.Data b] [AdjointCandidate.Data b.base] :=
    AppendBlock.prefixMap (InstantiationCandidate.width b) (InstantiationCandidate.pressureWidth b)
  reduction.pipeMaps <| reference.pipeMaps <| instantiation.pipeMaps <| adjoint.pipeMaps <|
    (AdjointCandidate.baseInput b.base).pipeMaps <|
    (ShapeCandidate.baseInput b.base.base).pipeMaps (RowActuators.rowInput b.base.base)

private theorem linkedRowInput_eval (s : LinkedPotentials.Layout n) (w : Tensor (LinkedPotentials.Data s)) :
    PotentialEntry.read (linkedRowInput s) w =
      RowActuators.rowData s.base.base.base (LinkedPotentials.rowCandidate s.base (LinkedPotentials.baseData s w)) := by
  let b := s.base
  let reduction : TensorMap [LinkedPotentials.Data s] [ReductionCandidate.Data b] :=
    AppendBlock.prefixMap (LinkedPotentials.width s) s.extraWidth
  let reference : TensorMap [ReductionCandidate.Data b] [ReferenceInstantiation.Data b] :=
    AppendBlock.prefixMap (ReductionCandidate.width b) (ReductionCandidate.linksWidth b)
  let instantiation : TensorMap [ReferenceInstantiation.Data b] [InstantiationCandidate.Data b] :=
    ReferenceInstantiation.baseInput b
  let adjoint : TensorMap [InstantiationCandidate.Data b] [AdjointCandidate.Data b.base] :=
    AppendBlock.prefixMap (InstantiationCandidate.width b) (InstantiationCandidate.pressureWidth b)
  exact read_walls_path reduction reference instantiation adjoint (AdjointCandidate.baseInput b.base)
    (ShapeCandidate.baseInput b.base.base) (RowActuators.rowInput b.base.base) w

/-- The cell layouts read the original row witness inside the cumulative
instance and reduction tensor. -/
def reductionRowView (s : InstanceData.Reduction.Layout n width c nE nM) :
    TensorMap [InstanceData.Reduction.Data s] [RowShift.Data (InstanceData.Reduction.rowLayout s).rowShift] :=
  (InstanceData.Reduction.potentialInput s).pipeMaps (linkedRowInput s.base.base)

theorem reductionRowView_eval (s : InstanceData.Reduction.Layout n width c nE nM)
    (w : Tensor (InstanceData.Reduction.Data s)) :
    PotentialEntry.read (reductionRowView s) w =
      let row := LinkedPotentials.rowCandidate s.base.base.base
        (ReductionAdjoint.reductionData s.base (InstanceData.Reduction.root s w))
      RowActuators.rowData (InstanceData.Reduction.rowLayout s) row :=
  (PotentialEntry.read_pipe _ _ _).trans (linkedRowInput_eval s.base.base (InstanceData.Reduction.potentialData s w))

theorem reduction_mesh_eq (s : InstanceData.Reduction.Layout n width c nE nM)
    (w : Tensor (InstanceData.Reduction.Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (InstanceData.Reduction.parameters s) (Fin c) nE nM)
    (count : D.mesh.count = n) (B : ReductionEntries (InstanceData.Reduction.parameters s)) :
    CellCalculusLayout.mesh (InstanceData.Reduction.rowLayout s).rowShift
      (PotentialEntry.read (reductionRowView s) w) =
      (InstanceData.Reduction.decodedData s w reps D count B).mesh := by
  rw [InstanceData.Reduction.decodedMesh_eq, InstanceData.Reduction.wallData_eq, reductionRowView_eval]
  rfl

/-- Project the existing row certificate through the cumulative witness. -/
def reductionRowWitness (s : InstanceData.Reduction.Layout n width c nE nM)
    (w : (InstanceData.Reduction.certificate s).witness) :
    (RowShift.certificate (InstanceData.Reduction.rowLayout s).rowShift).witness :=
  let b := s.base.base
  let v := InstanceData.Reduction.rootWitness s w
  let frozen := ReductionAdjoint.baseWitness s.base v
  let linked := FrozenEnclosureCandidate.potentialWitness b frozen
  let red := LinkedPotentials.baseWitness b linked
  let ref := AppendBlock.baseWitness (ReferenceInstantiation.certificate b.base)
    (AdjointLinks.coefficientBlock (LinkedPotentials.parameters b)) red
  let cell := ReferenceInstantiation.cellWitness b.base ref
  let shape := CellConstants.shapeWitness (InstanceData.Reduction.rowLayout s) cell
  RowActuators.rowShiftWitness (InstanceData.Reduction.rowLayout s)
    (ShapeCandidate.baseWitness (InstanceData.Reduction.rowLayout s) shape)

set_option maxRecDepth 2400 in
private theorem reductionRowWitness_val (s : InstanceData.Reduction.Layout n width c nE nM)
    (w : (InstanceData.Reduction.certificate s).witness) :
    (reductionRowWitness s w).val =
      let row := LinkedPotentials.rowCandidate s.base.base.base
        (ReductionAdjoint.reductionData s.base (InstanceData.Reduction.root s w.val))
      RowActuators.rowData (InstanceData.Reduction.rowLayout s) row := rfl

theorem reduction_geometry (s : InstanceData.Reduction.Layout n width c nE nM)
    (w : (InstanceData.Reduction.certificate s).witness)
    (degrees : CellCalculusLayout.positiveDegrees (InstanceData.Reduction.rowLayout s).rowShift) :
    CellCalculusLayout.Geometry (InstanceData.Reduction.rowLayout s).rowShift
      (PotentialEntry.read (reductionRowView s) w.val) := by
  let r := (InstanceData.Reduction.rowLayout s).rowShift
  let G := CellCalculusLayout.Geometry r
  have e : (reductionRowWitness s w).val = PotentialEntry.read (reductionRowView s) w.val :=
    (reductionRowWitness_val s w).trans (reductionRowView_eval s w.val).symm
  exact Eq.mp (congrArg G e) (CellCalculusLayout.geometry_of_rowShift r (reductionRowWitness s w) degrees)

end
end AlpogeBuckmaster.Translation.CellCalculusRecord
