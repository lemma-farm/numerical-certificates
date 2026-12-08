import Translation.AssemblyPotentialNativeLocalStatic
import Translation.AssemblyPotentialNativeLocalSound
import Translation.AssemblyGammaNativeProjection
import Translation.AssemblyPotentialNativeGramProjections

namespace AlpogeBuckmaster.Translation.AssemblyPotential.Packed

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell Breakdown.CertCell.CellCalculus CellCalculusRecord Assembly AssemblyCellBlocks
open AssemblyCellBlocks.Packed
open CellReductionCredit (ScalarMap scalarAt scalarCoord constant constant_eval)
open CellReductionPivot (Arithmetic binary binary_eval entry entry_eval)
open AssemblyEntryChecksNative (vectorEntry vectorEntry_eval modeCostView modeCostView_eval)
open private errorMargin errorMargin_eval packedBlock from Translation.AssemblyRowFunctionalNativeBudgetPacked
open private wallEndpoint wallEndpoint_eval from Translation.CellCalculusRecord
open private box_at from Translation.AssemblyPotentialNativeCharges
open private offset leafCost groupCost radiusCost balanceCost from Translation.AssemblyPotentialNativeLocalStatic
noncomputable section
set_option hygiene false
set_option maxRecDepth 2400
set_option maxHeartbeats 1000000

variable {n k : ℕ} {shift : RowShift.Layout n} (l : FiniteLayout P shift k)
    {p : CellPlan n} (v : p.Inputs P l.rowCount k)

private theorem leafCost_at (K : Fin n) (ι : ℤ × ℤ) (j : Fin 6) (w : Tensor P)
    (h : ι ∈ (l.leaf.mesh.cells K).resolved) :
    let r := CellLeaf.decode l.leaf w K
    scalarAt (leafCost l K ι j) w =
      ![r.strainAbsorb ι,r.velocityAbsorb ι,r.curlAbsorb ι,r.boxPairCurl ι,r.boxPairStrain ι,r.boxPairVelocity ι] j := by
  intro r
  change read (leafCost l K ι j) w scalarCoord = _
  fin_cases j <;>
    simp [leafCost,h,r,CellLeaf.decode,CellLeaf.floorVector_of_mem,CellLeaf.penaltyVector_of_mem,
      read_pipeMaps,vectorEntry_eval] <;> rfl

variable (w : Tensor P) (D : CellLayerData k C e m)
    (same : l.toLayout.mesh w = D.mesh)

local notation "J" => fun K : Fin D.mesh.count => (Fin.cast (Eq.symm (congrArg CellMesh.count same)) K : Fin n)
local notation "Q" => l.withCharges w D same
local notation "R" => l.decodeWithPins w D same
local notation "L" => p.axes l w D same
local notation "U" => v.couplingLayout l w D same

theorem staticModeCost_at (K : Fin D.mesh.count) (ι : ℤ × ℤ) (j : Fin 13) :
    scalarAt (AssemblyRows.staticRowModeCost l v (J K) ι j) w =
      realColumn ((L).cell K) (v.blockTables l w D same K).modeScalars j ι := by
  have projection : AssemblyRows.staticRowModeCost l v (J K) ι j =
      modeCostView L (packedBlock l w D same v) K ι j := by
    rcases D with ⟨cert,pieces,bounds,given,hess,labels,order,mesh,rows,data,errors,
      charges,pins,actuators,coercivity,form,pinWeight⟩
    change l.toLayout.mesh w = mesh at same
    subst mesh
    rfl
  rw [projection]
  exact modeCostView_eval L (packedBlock l w D same v) (fun K => v.codes (J K)) w K ι j

set_option maxHeartbeats 1800000 in
theorem staticLocalOperands_matches (model : InstanceModel.Layout n)
    (data : TensorMap [P] [InstanceModel.Data model])
    (modelAt : ∀ K, D.modelErrors K = InstanceModel.errors model (read data w) (J K))
    (row : (RowShift.certificate shift).witness) (rowAt : row.val = l.toLayout.rowData w)
    (actuator : Fin D.mesh.count → ℕ → ℝ → Breakdown.Space → Breakdown.Space) :
    (staticLocalOperands l v model data).Matches w
      (decodeAssembly (D := Q) L (v.blockTables l w D same) actuator)
      (AssemblyCouplingPacked.decode U w) J := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro K j
    let header := localStrictInputs (v.coupling (J K)) (offset l v (J K) 2)
    change read (header.pipeMaps (vectorEntry j)) w scalarCoord = _
    simp only [header,localStrictInputs,read_pipeMaps,vectorEntry_eval]
    fin_cases j <;> rfl
  · intro K j
    change scalarAt (errorMargin model data (J K) (![6,7,2,3] j)) w = _
    rw [errorMargin_eval]
    change _ = ![(D.modelErrors K).strainHigh,(D.modelErrors K).vorticityGradHigh,
      (D.modelErrors K).strain,(D.modelErrors K).vorticityGrad] j
    rw [modelAt K]
    fin_cases j <;> rfl
  · intro K ι j
    have h := staticModeCost_at l v w D same K ι (![3,4,5,11,12] j)
    fin_cases j <;> exact h
  · intro K ι j
    have h : ι.val ∈ (l.leaf.mesh.cells (J K)).resolved := by
      change ι.val ∈ (shift.mesh.cells (J K)).resolved
      rw [← AssemblyGamma.resolved_at_native l w D same K]
      exact ι.property
    have eq : (R).leaves K = CellLeaf.decode l.leaf w (J K) :=
      ((l.fields w D same).toPaper_at Q same K).2.1
    change scalarAt (leafCost l (J K) ι.val j) w =
      ![((R).leaves K).strainAbsorb ι.val,((R).leaves K).velocityAbsorb ι.val,((R).leaves K).curlAbsorb ι.val,
        ((R).leaves K).boxPairCurl ι.val,((R).leaves K).boxPairStrain ι.val,((R).leaves K).boxPairVelocity ι.val] j
    rw [eq]
    exact leafCost_at l (J K) ι.val j w h
  · intro K ι j
    exact balanceMap_at U w K ι j
  · intro K g j
    change scalarAt (groupCost l v (J K) g.val j) w = _
    have hg : g.val < (v.couplingCodes (J K)).groups := g.isLt
    rw [groupCost,dite_eq_left hg,entry_eval]
    change read (((v.coupling (J K)).pipeMaps (TreeCandidate.Packed.realMatrix (offset l v (J K) 4))) :
      Values P (Mat (v.couplingCodes (J K)).groups 6)) w (pairCoord ⟨g.val,hg⟩ j) = _
    rw [read_pipeMaps]
    fin_cases j <;> rfl
  · intro K
    let j := J K
    let r₂ := l.toLayout.walls.pipeMaps (wallEndpoint j 1)
    have hb : (l.toLayout.mesh w).box j = D.mesh.box K := box_at same K
    have hr : scalarAt r₂ w = (D.mesh.box K).r₂ := by
      unfold scalarAt r₂
      rw [TensorMap.pipeMaps_eval,projection_tuple l.toLayout.walls w,wallEndpoint_eval, l.toLayout.walls_eq]
      exact congrArg (fun b : Breakdown.CellCert.CellAnalysis.CellBox => b.r₂) hb
    change scalarAt (if (shift.mesh.cells j).axis then binary .div r₂ r₂ else r₂) w =
      (D.mesh.box K).r₂ / (D.mesh.box K).lineWeight (D.mesh.box K).r₂
    rw [AssemblyGamma.axis_at_native l w D same K row rowAt]
    by_cases h : (D.mesh.box K).r₁ = 0 <;>
      simp [h,binary_eval,Arithmetic.scalar,hr,Breakdown.CellCert.CellAnalysis.CellBox.lineWeight]
  · intro K
    exact ((l.fields w D same).toPaper_at Q same K).2.2.2.2.1
  · intro K
    rfl
  · intro K
    rfl
  · intro K
    exact (AssemblyGamma.resolved_at_native l w D same K).symm
  · intro K
    exact (AssemblyGamma.band_at_native l w D same K).symm

end
end AlpogeBuckmaster.Translation.AssemblyPotential.Packed
