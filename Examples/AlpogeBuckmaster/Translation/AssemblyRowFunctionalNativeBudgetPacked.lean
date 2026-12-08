import Translation.AssemblyRowFunctionalNativeBudgetOperands
import Translation.AssemblyCellCouplingStatic
import Translation.AssemblyRowFunctionalNativeActuatorCapViews

namespace AlpogeBuckmaster.Translation.AssemblyRows

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly AssemblyCellBlocks.Packed
open CellReductionCredit (ScalarMap scalarAt scalarCoord constant constant_eval)
open CellReductionPivot (finiteSum)
open AssemblyEntryChecksNative (modeCostView modeCostView_eval vectorEntry vectorEntry_eval)
noncomputable section
set_option hygiene false
set_option maxHeartbeats 1500000

private def leafMargin (l : CellLeaf.Layout P n) (K : Fin n) (ι : ℤ × ℤ) (i : Fin 3) :
    ScalarMap P :=
  if h : ι ∈ (l.mesh.cells K).resolved then
    ((l.field K ⟨ι,h⟩).penalties).pipeMaps (vectorEntry (![1,0,2] i))
  else constant 0

private theorem leafMargin_eval (l : CellLeaf.Layout P n) (K : Fin n) (ι : ℤ × ℤ)
    (i : Fin 3) (w : Tensor P) :
    scalarAt (leafMargin l K ι i) w =
      ![(CellLeaf.decode l w K).boxStrain ι, (CellLeaf.decode l w K).boxCurl ι,
        (CellLeaf.decode l w K).boxVelocity ι] i := by
  by_cases h : ι ∈ (l.mesh.cells K).resolved
  · change TreeCandidate.Program.read (leafMargin l K ι i) w scalarCoord = _
    rw [leafMargin, dite_eq_left h, read_pipeMaps, vectorEntry_eval]
    fin_cases i <;> simp [CellLeaf.decode, CellLeaf.penaltyVector, h,
      CellLeaf.projected, TreeCandidate.Program.read]
  · fin_cases i <;> simp [leafMargin, CellLeaf.decode, CellLeaf.penaltyVector, h]

private def pairMargin {shift : RowShift.Layout n} (l : CellCalculusRecord.FiniteLayout P shift k)
    (K : Fin n) (ι : ℤ × ℤ) : ScalarMap P :=
  finiteSum (List.ofFn fun i : Fin (l.slackCount K) =>
    if (l.slackLabel K i).val = ι then (l.slackWeights K).pipeMaps (vectorEntry i) else constant 0)

private theorem pairMargin_eval {shift : RowShift.Layout n} (l : CellCalculusRecord.FiniteLayout P shift k)
    (K : Fin n) (ι : ℤ × ℤ) (w : Tensor P) :
    scalarAt (pairMargin l K ι) w = (l.pairSlack w).weightAt K ι := by
  simp only [pairMargin, CellReductionPivot.finiteSum_eval, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply, EntryChargeData.PairSlackTables.weightAt]
  congr 1
  funext i
  change _ = if (l.slackLabel K i).val = ι then _ else _
  split_ifs with h
  · change TreeCandidate.Program.read ((l.slackWeights K).pipeMaps (vectorEntry i)) w scalarCoord = _
    rw [read_pipeMaps, vectorEntry_eval]
    rfl
  · exact constant_eval w 0

private def errorMargin (s : InstanceModel.Layout n) (model : Values P (InstanceModel.Data s))
    (K : Fin n) (j : Fin 9) : ScalarMap P :=
  model.pipeMaps (tensorMap [x] =>
    letTensor a : R0 := CellRows.endpoint x (InstanceModel.errorAddress s K j).val;
    yieldTensors [a])

private theorem errorMargin_eval (s : InstanceModel.Layout n) (model : Values P (InstanceModel.Data s))
    (K : Fin n) (j : Fin 9) (w : Tensor P) :
    scalarAt (errorMargin s model K j) w =
      InstanceModel.errorValue s (TreeCandidate.Program.read model w) K j := by
  change TreeCandidate.Program.read (errorMargin s model K j) w scalarCoord = _
  rw [errorMargin, read_pipeMaps]
  change (CellRows.endpoint (.here : Slot [InstanceModel.Data s] _)
    (InstanceModel.errorAddress s K j).val).eval
      (.cons (TreeCandidate.Program.read model w) .nil) scalarCoord = _
  exact CellRows.endpoint_eval _ _ (InstanceModel.errorAddress s K j) _

variable {shift : RowShift.Layout n} (l : CellCalculusRecord.FiniteLayout P shift k)
  (w : Tensor P) (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
  {p : CellPlan n} (v : p.Inputs P l.rowCount k)
local notation "L" => CellPlan.axes l w D same p
local notation "Q" => CellCalculusRecord.FiniteLayout.withCharges l w D same

private def packedBlock : Values P (CVec (width L)) :=
  (p.width_axes l w D same).symm ▸ v.blocks

variable (ms : InstanceModel.Layout n) (model : Values P (InstanceModel.Data ms)) (pi : ScalarMap P)

/-- Project each numerical operand from its original common tensor. Long
errors are zero in the native cell-calculus decoder. -/
def packedBudgetOperands : RowBudgetOperands P (Q).mesh.count where
  cell K i := packedCellCost (D := Q) L (packedBlock l w D same v) K i
  mode K ι i := modeCostView (D := Q) L (packedBlock l w D same v) K ι i
  errors K j := errorMargin ms model (K.cast (congrArg CellMesh.count same).symm) (![0,4,1,5,8] j)
  long _ _ := constant 0
  leaf K := leafMargin l.leaf (K.cast (congrArg CellMesh.count same).symm)
  pairSlack K := pairMargin l (K.cast (congrArg CellMesh.count same).symm)
  group K j b :=
    let K' : Fin n := K.cast (congrArg CellMesh.count same).symm
    if h : j < (v.couplingCodes K').groups
      then NativeProgram.groupCapView (v.coupling K') ⟨j,h⟩ b else constant 0
  pi := pi

theorem packedBudgetOperands_matches
    (modelEval : ∀ K : Fin D.mesh.count, D.modelErrors K =
      InstanceModel.errors ms (TreeCandidate.Program.read model w) (K.cast (congrArg CellMesh.count same).symm))
    (hpi : scalarAt pi w = Real.pi)
    (actuator : Fin D.mesh.count → ℕ → ℝ → Breakdown.Space → Breakdown.Space) :
    RowBudgetOperands.Matches (D := Q) (R := l.decodeWithPins w D same)
      (packedBudgetOperands l w D same v ms model pi) w
      (AssemblyCellBlocks.decodeAssembly (D := Q) L (v.blockTables l w D same) actuator)
      (AssemblyCouplingPacked.decode (D := Q) (v.couplingLayout l w D same) w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hpi⟩
  · intro K
    dsimp only
    intro i
    let codes (K : Fin D.mesh.count) := v.codes (K.cast (congrArg CellMesh.count same).symm)
    have h := packedCellCost_eval (D := Q) L (packedBlock l w D same v) codes w K i
    fin_cases i <;> exact h
  · intro K ι
    dsimp only
    intro i
    let codes (K : Fin D.mesh.count) := v.codes (K.cast (congrArg CellMesh.count same).symm)
    have h := modeCostView_eval (D := Q) L (packedBlock l w D same v) codes w K
      ι (![0,1,9,10,11,12] i)
    fin_cases i <;> exact h
  · intro K
    dsimp only
    intro i
    change scalarAt (errorMargin ms model _ (![0,4,1,5,8] i)) w = _
    rw [errorMargin_eval]
    change _ = ![(D.modelErrors K).velocity, (D.modelErrors K).velocityHigh,
      (D.modelErrors K).vorticity, (D.modelErrors K).vorticityHigh, (D.modelErrors K).periodInverse] i
    rw [modelEval K]
    fin_cases i <;> rfl
  · intro K b
    have hf : (l.decode w D same).long K =
        (l.fields w D same).long (K.cast (congrArg CellMesh.count same).symm) :=
      ((l.fields w D same).toPaper_at Q same K).2.2.2.2.1
    cases b
    · change scalarAt (constant 0) w = ((l.decode w D same).long K).errVelocity
      rw [constant_eval, hf]
      rfl
    · change scalarAt (constant 0) w = ((l.decode w D same).long K).errVorticity
      rw [constant_eval, hf]
      rfl
  · intro K ι i
    let K' : Fin n := K.cast (congrArg CellMesh.count same).symm
    have hf : (l.decode w D same).leaves K = CellLeaf.decode l.leaf w K' :=
      ((l.fields w D same).toPaper_at Q same K).2.1
    change scalarAt (leafMargin l.leaf K' ι i) w =
      ![((l.decode w D same).leaves K).boxStrain ι, ((l.decode w D same).leaves K).boxCurl ι,
        ((l.decode w D same).leaves K).boxVelocity ι] i
    rw [hf]
    exact leafMargin_eval l.leaf K' ι i w
  · intro K ι
    let K' : Fin n := K.cast (congrArg CellMesh.count same).symm
    change scalarAt (pairMargin l K' ι) w = (l.decode w D same).pairSlackWeight K ι
    refine (pairMargin_eval l K' ι w).trans ?_
    rcases D with ⟨cert, pieces, bounds, given, hess, labels, order, mesh, rows, model, errors,
      charges, pins, actuators, coercivity, form, pinWeight⟩
    change l.toLayout.mesh w = mesh at same
    subst mesh
    rfl
  · intro K g b
    let K' : Fin n := K.cast (congrArg CellMesh.count same).symm
    have hg : g.val < (v.couplingCodes K').groups := g.isLt
    change scalarAt (if t : g.val < (v.couplingCodes K').groups then
      NativeProgram.groupCapView (v.coupling K') ⟨g.val,t⟩ b else constant 0) w = _
    rw [dite_eq_left hg]
    exact NativeProgram.groupCapView_at (v.couplingLayout l w D same) w K ⟨g.val,hg⟩ b

end
end AlpogeBuckmaster.Translation.AssemblyRows
