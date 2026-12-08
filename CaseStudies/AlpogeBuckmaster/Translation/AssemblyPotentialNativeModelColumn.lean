import Translation.AssemblyPotentialNativeModelColumnSchedule
import Translation.AssemblyPotentialNativeCouplingColumn
import Translation.AssemblyPotentialNativeLocalColumn
import Translation.AssemblyRowFunctionalNativeBandDegree
import Translation.AssemblyRowFunctionalNativeBandViews
import Translation.AssemblyRowFunctionalNativeRowSource
import Translation.InstanceDataReductionNativeRows
import Translation.CellLeafBasisCandidate

namespace AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram

open NumericalCertificates RealNode ComplexNode
open Breakdown.CertCell CellCalculus CellCalculusRecord
open AssemblyGamma AssemblyRows.NativeBand
open InstanceData.Reduction (Layout)
open InstanceData.Reduction.Native (Sources InputLayout rowModelInput rowModelInput_at)
open TreeCandidate.Program (read)
open private modelFactor from Translation.AssemblyPotentialNativeModelColumnSchedule
open private modelDegree_bound from Translation.AssemblyRowFunctionalNativeBandDegree
open private meshAt from Translation.CellLeafBasisCandidate
noncomputable section
set_option maxRecDepth 2200
set_option maxHeartbeats 1400000

variable {n width c e m : ℕ} {P : TensorTy}
variable (s : Layout n width c e m) (a : Sources s P)

set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh CellMesh.decodeMesh Matrix

private theorem modelFactor_poly (w : Tensor P) (K : Fin n) (f : InstanceModel.Field)
    (α : ℤ × ℤ) (i j : Fin 3) :
    columnPoly (modelFactor s a K f α i j) w =
      reference (((a.cells.forReduction s a.reduction).toLayout.mesh w).box K)
        (InstanceModel.polynomial s.model (InstanceData.Reduction.polynomialData s (a.data w))
          K f α (3 * i.val + j.val)).coef := by
  unfold modelFactor
  rw [referenceColumn_poly _ _ _ _ ((a.cells.forReduction s a.reduction).toLayout.endpoints_eq w K)]
  have bound : (InstanceModel.polynomial s.model (read (rowModelInput s a) w)
      K f α (3 * i.val + j.val)).deg ≤ nativeCouplingDegree s K :=
    modelDegree_bound s.model (read (rowModelInput s a) w) K f α _
  rw [modelCoefficientTerm_read _ _ _ _ _ _ _ _ bound]
  rw [reference_crossPad]
  change reference _ (InstanceModel.polynomial s.model (PotentialEntry.read (rowModelInput s a) w)
    K f α _).coef = _
  rw [rowModelInput_at]

theorem nativeModelColumn_poly (v : InputLayout s a) (w : Tensor P)
    (K : Fin (v.layerSource s a w).mesh.count) (α : ℤ × ℤ) (i j : Fin 12) :
    let l := a.cells.forReduction s a.reduction
    let D := v.layerSource s a w
    let same := v.sameMesh s a w
    columnPoly (nativeModelColumn s a (TreeRowNative.nativeCell l w D same K) α i j) w =
      couplingPoly (v.inputs s a w).D K α i j := by
  intro l D same
  let J := TreeRowNative.nativeCell l w D same K
  have box : (l.toLayout.mesh w).box J = D.mesh.box K := (meshAt same.symm K).1.symm
  unfold nativeModelColumn couplingPoly
  rw [couplingColumn_poly]
  simp only [modelFactor_poly]
  have sameBox : ((a.cells.forReduction s a.reduction).toLayout.mesh w).box J =
      (v.inputs s a w).D.mesh.box K := by
    change _ = (l.withCharges w D same).mesh.box K
    exact box
  refine congrArg₂ (fun S G => couplingMatrixPoly S G i j) ?_ ?_
  all_goals
    funext u v
    apply congrArg₂ reference sameBox
    rfl

section Leaf
variable {shift : RowShift.Layout n} {k : ℕ} (l : FiniteLayout P shift k)

theorem nativeLocalColumn_poly (w : Tensor P) (D : CellLayerData k C e m)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)
    (ι : (shift.mesh.cells (TreeRowNative.nativeCell l w D same K)).resolved) (i j : Fin 12) :
    columnPoly (nativeLocalColumn l (TreeRowNative.nativeCell l w D same K) ι i j) w =
      nativeLocalMatrixPoly l w D same K ι.val i j := by
  unfold nativeLocalColumn nativeLocalMatrixPoly localMatrixPoly
  let J := TreeRowNative.nativeCell l w D same K
  have bound : max (l.leafField J ι).dr (l.leafField J ι).dz ≤ nativeLocalDegree l J := by
    exact Finset.le_sup (f := fun τ : (shift.mesh.cells J).resolved =>
      max (l.leafField J τ).dr (l.leafField J τ).dz) (Finset.mem_univ ι)
  rw [padColumn_poly _ _ bound, localColumn_poly]
  have member : ι.val ∈ (l.leaf.mesh.cells J).resolved := ι.property
  change _ = (if h : ι.val ∈ (l.leaf.mesh.cells J).resolved then
    localCoefficientsPoly (CellLeaf.projected (l.leaf.field J ⟨ι.val,h⟩).coefficients w) else 0) i j
  rw [dite_eq_left member]
  rfl

end Leaf
end
end AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram
