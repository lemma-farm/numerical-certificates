import Translation.InstanceDataReductionEvalArgs
import Translation.InstanceDataReductionModel
import Translation.InstanceDataModelEval

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.CertCell.CellCalculus (ownSolid)
noncomputable section

private theorem box_of_mesh_eq {M N : Breakdown.CertCell.CellMesh} (h : M = N) (K : Fin M.count) :
    M.box K = N.box (K.cast (congrArg Breakdown.CertCell.CellMesh.count h)) := by
  cases h
  rfl

/-- The point evaluator on the shared wall and polynomial blocks computes
the exact four model fields of the cumulative reduction on a cell's solid. -/
theorem cellEvaluate_ownSolid (s : Layout n width c nE nM) (w : Tensor (Data s))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) (Fin c) nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) (K : Fin n) (σ : ℝ) (y : Space) :
    let d := decodedData s w reps D count B
    y ∈ ownSolid d.mesh.box K →
    (InstanceModel.cellEvaluate s.model K d.azimuthOrder).eval
      (.cons (polynomialData s w) (.cons (wallData s w)
        (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil)))) =
      InstanceModel.modelTensor d.model d.mesh.box d.azimuthOrder σ y := by
  intro d hy
  have boxes (L : Fin n) : d.mesh.box L = CellMesh.decodeBox (wallData s w) L :=
    box_of_mesh_eq (decodedMesh_eq s w reps D count B) L
  exact InstanceModel.installedCellEvaluate_ownSolid s.model K (polynomialData s w) (wallData s w)
    d rfl (model_installed s w reps D count B) boxes σ y hy

/-- The cumulative tensor needs no separately supplied mesh or polynomial
tensor to evaluate the decoded model. -/
theorem modelEvaluate_ownSolid (s : Layout n width c nE nM) (w : Tensor (Data s))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) (Fin c) nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) (K : Fin n) (σ : ℝ) (y : Space) :
    let d := decodedData s w reps D count B
    y ∈ ownSolid d.mesh.box K →
    (modelEvaluate s K).eval (.cons w (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil))) =
      InstanceModel.modelTensor d.model d.mesh.box d.azimuthOrder σ y := by
  intro d hy
  rw [modelEvaluate, TensorMap.pipeMaps_eval, modelEvalArgs_eval]
  exact cellEvaluate_ownSolid s w reps D count B K σ y hy

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction
