import Translation.AssemblyRowFunctionalNativeBudgetCoverage

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode ComplexNode
open Breakdown Breakdown.CertCell Assembly CellCalculus Breakdown.CellCert.CellAnalysis
open AssemblyRows AssemblyRows.NativeProgram AssemblyGamma.NativeCertificate
open AssemblyCellBlocks AssemblyCellBlocks.Packed
open CellReductionCredit (ScalarMap scalarAt constant constant_eval)
open private strictScalar harmonicLabels from Translation.AssemblyRowFunctionalNativeBudgetSchedule
open private harmonicBudget_pos from Translation.AssemblyRowFunctionalNativeBudgetCoverage
open private constantCheck from Translation.AssemblyRowFunctionalNativeBudgetProgram
open private budgetCell_mem leakLabels_at pairSlackMem_at from Translation.AssemblyRowFunctionalNativeBudgetWeakReplay
noncomputable section
set_option hygiene false
set_option maxRecDepth 2400
set_option maxHeartbeats 2600000

private theorem checkedStrictMargins {D : CellLayerData k C e' m'}
    {R : CellCalculusEntry D} (blocks : AssemblyEntry D R) (coupling : CouplingEntries D R)
    (operands : RowBudgetOperands P D.mesh.count) (x : Tensor P)
    (matched : operands.Matches x blocks coupling)
    (positive : ∀ i, 0 < scalarAt (strictBudgetMap blocks coupling operands i) x) :
    StrictMargins (rowStrictResiduals blocks coupling) := by
  classical
  refine ⟨?_, trivial⟩
  intro o
  let i : RowStrictIndex coupling := (Fintype.equivFin _).symm (o 0)
  change 0 < rowStrictResiduals blocks coupling i
  exact (congrArg (fun margin : ℝ => 0 < margin)
    (strictBudgetMap_at blocks coupling operands x matched i)).mp (positive i)

variable {n width c e m : ℕ} {P : TensorTy}
variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
local notation "l" => a.cells.forReduction s a.reduction
local notation "model" => rowModelInput s a
local notation "degree" => staticCrossDegree s
local notation "ops" => staticRowBudgetOperands l v.assembly s.model model rowPiMap

variable (w : (staticRowBudgetCertificate l v.assembly s.model model rowPiMap degree).witness)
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

local notation "strict" => staticStrictRowBudgets l v.assembly s.model model rowPiMap

private theorem strictScalar_pos (x : Tensor P) (f : ScalarMap P) (pass : Tested (strictScalar f) x) :
    0 < scalarAt f x := by
  have h := positive_sound (TreeGaugePhysical.stackScalars fun _ : Fin 1 => f) x pass .nil trivial
  have eq := TreeGaugePhysical.stackScalars_read (fun _ : Fin 1 => f) x 0
  exact (congrArg (fun v : ℝ => 0 < v) eq).mp (h.1 (vecCoord 0))

private theorem readStrict (K : Fin n) (f : ScalarMap P) (hf : strictScalar f ∈ strict K) :
    0 < scalarAt f w.val :=
  strictScalar_pos w.val f (tested_of_witness _ w
    (budgetCell_mem s a v K _ (List.mem_append_left _ (List.mem_append_right _ hf))))

private theorem costsBudget_pos (K : Fin n) (i : RowStrictAxis Q K .costs) :
    0 < scalarAt (strictBudgetMap A Q ops ⟨K, .costs, i⟩) w.val := by
  classical
  apply readStrict s a v w K
  unfold staticStrictRowBudgets
  apply List.mem_map_of_mem
  repeat apply List.mem_append_left
  fin_cases i
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.head _)
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))

private theorem pairSlackBudget_pos (K : Fin (D₀).mesh.count)
    (i : ↥((R₁).pairSlackLabels K)) :
    0 < scalarAt (strictBudgetMap (D := D₁) (R := R₁) A Q ops ⟨K, .pairSlack, i⟩) w.val := by
  classical
  apply readStrict s a v w (K.cast (congrArg CellMesh.count same).symm)
  have h := pairSlackMem_at l w.val D₀ same K i
  unfold staticStrictRowBudgets
  rw [List.mem_map]
  simp only [List.mem_append]
  exact ⟨_, Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨_, Finset.mem_toList.mpr h, rfl⟩)))), rfl⟩

private theorem frequencyBudget_pos (K : Fin n) (i : RowStrictAxis Q K .frequency) :
    0 < scalarAt (strictBudgetMap A Q ops ⟨K, .frequency, i⟩) w.val := by
  classical
  apply readStrict s a v w K
  unfold staticStrictRowBudgets
  rw [List.mem_map]
  simp only [List.mem_append]
  exact ⟨_, Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨_, Finset.mem_toList.mpr i.2, rfl⟩))), rfl⟩

private theorem partnersBudget_pos (K : Fin n) (i : RowStrictAxis Q K .partners) :
    0 < scalarAt (strictBudgetMap A Q ops ⟨K, .partners, i⟩) w.val := by
  classical
  rcases i with ⟨g,ι⟩
  apply readStrict s a v w K
  unfold staticStrictRowBudgets
  rw [List.mem_map]
  simp only [List.mem_append]
  refine ⟨_, Or.inl (Or.inr ?_), rfl⟩
  exact List.mem_flatMap.mpr ⟨g, List.mem_finRange g, List.mem_map.mpr ⟨ι.val,
    Finset.mem_toList.mpr ι.2, by simp [strictBudgetMap, constantCheck, leakLabels_at s a v w K]⟩⟩

private theorem deactSource_at {g : RowShift.Layout n} {p : CellPlan n}
    (cells : CellCalculusRecord.FiniteLayout P g k) (x : Tensor P)
    (data : CellLayerData k C e' m') (sameMesh : cells.toLayout.mesh x = data.mesh)
    (tables : p.Inputs P cells.rowCount k) (K : Fin data.mesh.count) :
    let coupled := AssemblyCouplingPacked.decode
      (D := cells.withCharges x data sameMesh) (R := cells.decodeWithPins x data sameMesh)
      (tables.couplingLayout cells x data sameMesh) x
    let J := K.cast (congrArg CellMesh.count sameMesh).symm
    let axes := g.mesh.cells J
    ∀ i : deactSources (cells.withCharges x data sameMesh) K (coupled.potential K),
      i.val ∈ ((axes.tested ×ˢ harmonicLabels cells tables J).image (fun x => x.1 - x.2)).filter
        (fun ι => ι ∉ axes.resolved ∧ ι ∉ axes.band) := by
  rcases data with ⟨cert, pieces, bounds, given, hess, labels, order, mesh, rows, coefficients,
    errors, charges, pins, actuators, coercivity, form, pinWeight⟩
  change cells.toLayout.mesh x = mesh at sameMesh
  subst mesh
  intro coupled J axes i
  exact i.property

private theorem sourcesBudget_pos (K : Fin n)
    (i : ↥(deactSources D₁ K ((Q).potential K))) :
    0 < scalarAt (strictBudgetMap (D := D₁) (R := R₁) A Q ops ⟨K, .sources, i⟩) w.val := by
  classical
  apply readStrict s a v w K
  have index : K.cast (congrArg CellMesh.count same).symm = K := Fin.ext rfl
  have member := deactSource_at l w.val D₀ same v.assembly K i
  rw [index] at member
  unfold staticStrictRowBudgets
  rw [List.mem_map]
  simp only [List.mem_append]
  exact ⟨_, Or.inr (List.mem_map.mpr ⟨i.val, Finset.mem_toList.mpr member,
    by simp only [strictBudgetMap, constantCheck, leakLabels_at s a v w K]⟩), rfl⟩

private theorem strictBudget_positive (mesh : IsCellMesh (D₁).mesh)
    (i : RowStrictIndex Q) : 0 < scalarAt (strictBudgetMap A Q ops i) w.val := by
  rcases i with ⟨K,kind,i⟩
  cases kind
  · exact costsBudget_pos s a v w K i
  · exact pairSlackBudget_pos s a v w K i
  · exact frequencyBudget_pos s a v w K i
  · exact partnersBudget_pos s a v w K i
  · exact harmonicBudget_pos s a v w mesh K i
  · exact sourcesBudget_pos s a v w K i

/-- The checked scalar schedules give the budget margins on the assembled entries. -/
private theorem rowBudgetChecks_of_schedule
    (matched : (ops).Matches w.val A Q) (mesh : IsCellMesh (D₁).mesh) :
    NativeRowBudgetChecks (D := D₁) (R := R₁) A Q :=
  ⟨v.rowWeakBudgetChecks_of_schedule s a w matched,
    checkedStrictMargins A Q ops w.val matched (strictBudget_positive s a v w mesh)⟩

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
