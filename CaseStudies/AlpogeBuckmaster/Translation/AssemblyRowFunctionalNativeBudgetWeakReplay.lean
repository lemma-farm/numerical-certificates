import Translation.AssemblyRowFunctionalNativeBudgetSchedule
import Translation.AssemblyRowFunctionalNativeBandDegree
import Translation.AssemblyRowFunctionalNativeRowSource
import Translation.AssemblyRowFunctionalNativeOwn
import Translation.PairSurrogatePackedTables

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode ComplexNode
open Breakdown Breakdown.CertCell Assembly CellCalculus Breakdown.CellCert.CellAnalysis
open AssemblyRows AssemblyRows.NativeProgram AssemblyGamma.NativeCertificate
open AssemblyCellBlocks AssemblyCellBlocks.Packed
open private flagSet from Translation.AssemblyCellBlocks
open CellReductionCredit (ScalarMap scalarAt constant constant_eval)
open private weakMargins_of_nonneg from Translation.AssemblyRowFunctionalNativeBudget
open AssemblyElimination (weakTable_nonneg)
open private leakLabels activeActuators slackLabels partners groupHarmonics harmonicLabels isLow
  weakScalar strictScalar from Translation.AssemblyRowFunctionalNativeBudgetSchedule
noncomputable section
set_option hygiene false
set_option maxRecDepth 2400
set_option allowUnsafeReducibility true in
attribute [local reducible] InputLayout.inputs
set_option maxHeartbeats 2600000

variable {n width c e m : ℕ} {P : TensorTy}
variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
local notation "l" => a.cells.forReduction s a.reduction
local notation "shift" => (rowLayout s).rowShift
local notation "model" => rowModelInput s a
local notation "degree" => staticCrossDegree s
local notation "ops" => staticRowBudgetOperands l v.assembly s.model model rowPiMap

variable (w : (staticRowBudgetCertificate l v.assembly s.model model rowPiMap degree).witness)
local notation "I" => v.inputs s a w.val
local notation "B" => entries s a v.shells v.offset w.val
local notation "D₀" => replayData s a w.val v.reps B
local notation "same" => cellMesh s a w.val v.reps B
local notation "L" => v.cellPlan.axes l w.val D₀ same
local notation "D₁" => (l).withCharges w.val D₀ same
local notation "R₁" => (l).decodeWithPins w.val D₀ same
local notation "A" => decodeAssembly (D := D₁) (R := R₁) L
  (v.assembly.blockTables l w.val D₀ same) (cellActuatorModel D₁)
local notation "Q" => AssemblyCouplingPacked.decode (D := D₁) (R := R₁) («L» := L)
  (v.assembly.couplingLayout l w.val D₀ same) w.val

local notation "all" => staticRowBudgetRegions l v.assembly s.model model rowPiMap degree
local notation "weak" => staticWeakRowBudgets l v.assembly s.model model rowPiMap
local notation "strict" => staticStrictRowBudgets l v.assembly s.model model rowPiMap

private theorem budgetCell_mem (K : Fin n) (r : Region P (AssemblyGamma.NativeCertificate.Tests 0))
    (hr : r ∈ weak K ++ strict K ++ staticRowHarmonicCover l v.assembly s.model model degree K) :
    r ∈ all := by
  exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨K,rfl⟩, hr⟩

private theorem weakScalar_nonneg (x : Tensor P) (f : ScalarMap P) (pass : Tested (weakScalar f) x) :
    0 ≤ scalarAt f x := by
  let values := TreeGaugePhysical.stackScalars fun _ : Fin 1 => f
  have h := weakTable_nonneg ⟨TreeCandidate.Program.read values x, weakTable_sound values x pass⟩ 0
  have eq := TreeGaugePhysical.stackScalars_read (fun _ : Fin 1 => f) x 0
  exact (congrArg (fun v : ℝ => 0 ≤ v) eq).mp h

private theorem leakLabels_at (K : Fin n) :
    ((A).blocks K).leakModes = leakLabels l v.assembly K := by
  let view := (v.cellPlan.width_axes l w.val D₀ same).symm ▸ v.assembly.blocks
  change flagSet ((L).cell K)
    (TreeCandidate.Program.read (TreeCandidate.Packed.intMatrix (v.assembly.codes K).labelFlags)
      (TreeCandidate.Program.read view w.val)) 0 = _
  exact congrArg (fun f => flagSet ((L).cell K) f 0)
    (TreeGaugePhysical.intMatrix_read (v.assembly.codes K).labelFlags (TreeCandidate.Program.read view w.val))

private theorem activeActuators_at (K : Fin n) :
    ((A).blocks K).actuatorRows = activeActuators l v.assembly K := by
  let view := (v.cellPlan.width_axes l w.val D₀ same).symm ▸ v.assembly.blocks
  let codes (K : Fin (I).D.mesh.count) := v.assembly.codes (K.cast (congrArg CellMesh.count same).symm)
  exact packed_actuatorLabels L codes view w.val (cellActuatorModel (I).D) K

private theorem pairSlackMem_at {g : RowShift.Layout n}
    (cells : CellCalculusRecord.FiniteLayout P g k) (x : Tensor P)
    (D : CellLayerData k C e' m') (meshEq : cells.toLayout.mesh x = D.mesh)
    (K : Fin D.mesh.count) (i : ↥((cells.decodeWithPins x D meshEq).pairSlackLabels K)) :
    i.val ∈ slackLabels cells (K.cast (congrArg CellMesh.count meshEq).symm) :=
  Eq.mp (congrArg (fun labels : Finset (ℤ × ℤ) => i.val ∈ labels)
    (PairSurrogate.Native.slack_at («l» := cells) x D meshEq K).1) i.property

private theorem low_at {g : RowShift.Layout n}
    (cells : CellCalculusRecord.FiniteLayout P g k) (x : Tensor P)
    (D : CellLayerData k C e' m') (sameMesh : cells.toLayout.mesh x = D.mesh)
    (K : Fin D.mesh.count) (ι : ℤ × ℤ) :
    ((cells.decodeWithPins x D sameMesh).long K).IsLowLabel ι =
      (|ι.1| ≤ (cells.longCut (K.cast (congrArg CellMesh.count sameMesh).symm) : ℤ)) :=
  congrArg (fun p : CellModelLong => p.IsLowLabel ι)
    ((cells.fields x D sameMesh).toPaper_at (cells.withCharges x D sameMesh) sameMesh K).2.2.2.2.1

private theorem actuatorBudget_mem (K : Fin n) (i : RowWeakAxis A K .actuator) :
    weakScalar (weakBudgetMap A Q ops ⟨K, .actuator, i⟩) ∈ weak K := by
  classical
  unfold staticWeakRowBudgets
  apply List.mem_map_of_mem
  repeat apply List.mem_append_left
  fin_cases i
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.head _)

private theorem leakBudget_mem (K : Fin n) (i : RowWeakAxis A K .leak) :
    weakScalar (weakBudgetMap A Q ops ⟨K, .leak, i⟩) ∈ weak K := by
  classical
  rcases i with ⟨ι,b⟩
  have hm : ι.val ∈ leakLabels l v.assembly K := leakLabels_at s a v w K ▸ ι.2
  unfold staticWeakRowBudgets
  rw [List.mem_map]
  simp only [List.mem_append]
  refine ⟨_, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_)))), rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨ι.val, Finset.mem_toList.mpr hm, ?_⟩
  cases b
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.head _)

private theorem strainPairMode_at {g : RowShift.Layout n}
    (cells : CellCalculusRecord.FiniteLayout P g k) (x : Tensor P)
    (D : CellLayerData k C e' m') (meshEq : cells.toLayout.mesh x = D.mesh)
    (K : Fin D.mesh.count) (ι : ℤ × ℤ)
    (h : ι ∈ D.mesh.resolved K ∩ (cells.decodeWithPins x D meshEq).pairSlackLabels K) :
    let K' := K.cast (congrArg CellMesh.count meshEq).symm
    ι ∈ slackLabels cells K' ∩ (g.mesh.cells K').resolved := by
  rcases D with ⟨cert, pieces, bounds, given, hess, labels, order, mesh, rows, coefficients,
    errors, charges, pins, actuators, coercivity, form, pinWeight⟩
  change cells.toLayout.mesh x = mesh at meshEq
  subst mesh
  exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).2, (Finset.mem_inter.mp h).1⟩

private theorem strainPairBudget_mem (K : Fin (D₁).mesh.count)
    (i : ↥((D₁).mesh.resolved K ∩ (R₁).pairSlackLabels K)) :
    weakScalar (weakBudgetMap (D := D₁) (R := R₁) A Q ops ⟨K, .strainPair, i⟩) ∈
      weak (K.cast (congrArg CellMesh.count same).symm) := by
  classical
  have mem := strainPairMode_at l w.val D₀ same K i.val i.property
  unfold staticWeakRowBudgets
  rw [List.mem_map]
  simp only [List.mem_append]
  refine ⟨_, Or.inl (Or.inl (Or.inl (Or.inr ?_))), rfl⟩
  exact List.mem_map.mpr ⟨i.val, Finset.mem_toList.mpr mem, rfl⟩

private theorem leakWeightBudget_mem (K : Fin n) (i : RowWeakAxis A K .leakWeight) :
    weakScalar (weakBudgetMap A Q ops ⟨K, .leakWeight, i⟩) ∈ weak K := by
  classical
  unfold staticWeakRowBudgets
  rw [List.mem_map]
  simp only [List.mem_append]
  refine ⟨_, Or.inl (Or.inl (Or.inr ?_)), rfl⟩
  refine List.mem_map.mpr ⟨i.val, Finset.mem_toList.mpr i.2, ?_⟩
  simp [weakBudgetMap, activeActuators_at s a v w K, activeGroups, isLow, low_at l w.val D₀ same K]; rfl

private theorem boxBudget_mem (K : Fin n) (i : RowWeakAxis A K .box) :
    weakScalar (weakBudgetMap A Q ops ⟨K, .box, i⟩) ∈ weak K := by
  classical
  rcases i with ⟨ι,b⟩
  unfold staticWeakRowBudgets
  rw [List.mem_map]
  simp only [List.mem_append]
  refine ⟨_, Or.inl (Or.inr ?_), rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨ι.val, Finset.mem_toList.mpr ι.2, ?_⟩
  cases b <;> simp [weakBudgetMap, isLow, low_at l w.val D₀ same K] <;>
    first | exact Or.inl rfl | exact Or.inr rfl

private theorem bandBudget_mem (K : Fin n) (i : RowWeakAxis A K .band) :
    weakScalar (weakBudgetMap A Q ops ⟨K, .band, i⟩) ∈ weak K := by
  classical
  rcases i with ⟨ι,b⟩
  unfold staticWeakRowBudgets
  rw [List.mem_map]
  simp only [List.mem_append]
  refine ⟨_, Or.inr ?_, rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨ι.val, Finset.mem_toList.mpr ι.2, ?_⟩
  cases b <;> simp [weakBudgetMap, isLow, low_at l w.val D₀ same K] <;>
    first | exact Or.inl rfl | exact Or.inr rfl

private theorem weakBudgetMap_mem (i : RowWeakIndex A) :
    weakScalar (weakBudgetMap A Q ops i) ∈ weak (i.1.cast (congrArg CellMesh.count same).symm) := by
  rcases i with ⟨K, kind, i⟩
  cases kind
  · exact actuatorBudget_mem s a v w K i
  · exact leakBudget_mem s a v w K i
  · exact strainPairBudget_mem s a v w K i
  · exact leakWeightBudget_mem s a v w K i
  · exact boxBudget_mem s a v w K i
  · exact bandBudget_mem s a v w K i

/-- Replay the checked weak scalar margins in the actual row tables. -/
theorem InputLayout.rowWeakBudgetChecks_of_schedule
    (matched : (ops).Matches w.val A Q) : WeakMargins (rowWeakResiduals A Q) := by
  apply weakMargins_of_nonneg
  intro i
  apply (congrArg (fun x : ℝ => 0 ≤ x) (weakBudgetMap_at A Q ops w.val matched i)).mp
  let K := i.1.cast (congrArg CellMesh.count same).symm
  have mem := weakBudgetMap_mem s a v w i
  exact weakScalar_nonneg w.val _ (tested_of_witness _ w
    (budgetCell_mem s a v K _ (List.mem_append_left _ (List.mem_append_left _ mem))))

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
