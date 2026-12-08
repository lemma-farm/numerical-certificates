import Certificate.DefectRowsSharedInputs
import Translation.DefectRows
import Translation.ReductionScalarBudgets
import Translation.WeightDerivativeMaximum

namespace AlpogeBuckmaster.Translation.DefectRows
open NumericalCertificates Breakdown Breakdown.CertCell
open Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation
open ReductionAdjoint (Layout parameters)
open private cellRadiusProgram from Certificate.DefectRowsSharedInputs
open private one from Translation.AppendBlock
noncomputable section

def finiteMeshRadius (s : RowFamily.Layout n) (w : Tensor (RowFamily.Data s)) : ℝ :=
  let walls := List.ofFn fun i : Fin n =>
    RowFamily.readScalar s w (CellMesh.wall i 1) + RowFamily.readScalar s w (CellMesh.wall i 3)
  walls.foldr max 0

theorem meshRadiusProgram_eval (s : RowFamily.Layout n) (w : Tensor (RowFamily.Data s)) (o : Coord []) :
    ((meshRadiusProgram s).eval (.cons w .nil)).get .here o = finiteMeshRadius s w := by
  let read (f : TensorMap [RowFamily.Data s] [R0]) := (f.eval (.cons w .nil)).get .here o
  have eval (i : Fin n) : read (cellRadiusProgram s i) =
      RowFamily.readScalar s w (CellMesh.wall i 1) +
      RowFamily.readScalar s w (CellMesh.wall i 3) := by
    change (∑ _ : Coord [], ∑ _ : Coord [],
      (RowFamily.readScalar s w (CellMesh.wall i 1) +
        RowFamily.readScalar s w (CellMesh.wall i 3))) = _
    simp [Coord]
  rw [meshRadiusProgram, WeightEnclosure.maxScalarMaps_eval,
    ← List.foldr_map (f := read) (g := max), List.map_ofFn]
  exact congrArg (fun f : Fin n → ℝ => (List.ofFn f).foldr max 0) (funext eval)

theorem finiteMeshRadius_eq (s : RowFamily.Layout n) (w : Tensor (RowFamily.Data s)) :
    finiteMeshRadius s w = meshRadius (CellMesh.decodeMesh s.mesh (RowFamily.meshData s w)) := by
  let edge (i : Fin n) := RowFamily.readScalar s w (CellMesh.wall i 1) +
    RowFamily.readScalar s w (CellMesh.wall i 3)
  have edges : List.ofFn edge = (List.ofFn (id : Fin n → Fin n)).map edge := by
    simp only [List.map_ofFn, Function.comp_id]
  change (List.ofFn edge).foldr max 0 =
    meshRadius (CellMesh.decodeMesh s.mesh (RowFamily.meshData s w))
  rw [edges, List.foldr_map, WeightEnclosure.foldr_max_toNNReal]
  have univ : (List.ofFn (id : Fin n → Fin n)).toFinset = Finset.univ := by
    ext i
    simp
  simp only [univ, meshRadius, CellMesh.decodeMesh, CellMesh.decodeBox, RowFamily.meshData_wall, edge]
  rfl

def budgetRowData (s : Layout n) (w : Tensor (ReductionScalarBudgets.Data s)) :
    Tensor (RowFamily.Data (ReductionScalars.shape s).rowShift.rows) :=
  let l := ReductionScalars.shape s
  let u := ReductionScalars.shapeData s (ReductionScalarBudgets.baseData s w)
  RowShift.rowData l.rowShift (RowActuators.rowData l (ShapeCandidate.baseData l u))

def budgetRowWitness (s : Layout n) (w : (ReductionScalarBudgets.certificate s).witness) :
    (RowFamily.certificate (ReductionScalars.shape s).rowShift.rows).witness :=
  let l := ReductionScalars.shape s
  let scalar := ReductionScalars.scalarWitness s (ReductionScalarBudgets.baseWitness s w)
  let shape := CertificateScalars.shapeWitness l scalar
  RowShift.rowWitness l.rowShift (RowActuators.rowShiftWitness l (ShapeCandidate.baseWitness l shape))

theorem budgetRowWitness_value (s : Layout n) (w : (ReductionScalarBudgets.certificate s).witness) :
    (budgetRowWitness s w).val = budgetRowData s w.val := by
  let l := ReductionScalars.shape s
  unfold budgetRowData
  rw [ReductionScalars.shapeData_eq]
  have h := ReductionScalars.cellWitness_value s
    (ReductionScalars.baseWitness s (ReductionScalarBudgets.baseWitness s w))
  change RowShift.rowData l.rowShift (RowActuators.rowData l (ShapeCandidate.baseData l
    (ReductionScalars.cellWitness s
      (ReductionScalars.baseWitness s (ReductionScalarBudgets.baseWitness s w))).val)) = _
  rw [h]
  rfl

def budgetRowScale (s : Layout n) (w : Tensor (ReductionScalarBudgets.Data s)) : ℝ :=
  CertificateScalars.value (ReductionScalars.shape s)
    (ReductionScalars.shapeData s (ReductionScalarBudgets.baseData s w)) .rowBound

def budgetRowBound (s : Layout n) (w : Tensor (ReductionScalarBudgets.Data s)) : ℝ :=
  (AppendBlock.blockData (ReductionScalarBudgets.prefixWidth s) w) (vecCoord 1)

theorem budgetRowScaleProgram_eval (s : Layout n) (w : Tensor (ReductionScalarBudgets.Data s)) (o : Coord []) :
    ((budgetRowScaleProgram s).eval (.cons w .nil)).get .here o = budgetRowScale s w := by
  rw [budgetRowScaleProgram, TensorMap.pipeMaps_eval, DefectBudgetCandidate.sharedShift_eval]
  rw [ReductionScalarBudgets.shapeView_eval]
  let l := ReductionScalars.shape s
  let table := CertificateScalars.shiftTable l (ReductionScalars.shapeData s (ReductionScalarBudgets.baseData s w))
  change (ShiftEnclosure.readAt (.here : Slot [ShiftEnclosure.Data l.rowShift.shift] _)
    ScalarField.rowBound.column).eval (.cons table .nil) o =
      ShiftEnclosure.packedEntry table 0 ScalarField.rowBound.column
  exact ShiftEnclosure.readAt_eval _ _ _ _

theorem budgetRowBoundProgram_eval (s : Layout n) (w : Tensor (ReductionScalarBudgets.Data s)) (o : Coord []) :
    ((budgetRowBoundProgram s).eval (.cons w .nil)).get .here o = budgetRowBound s w := by
  rw [budgetRowBoundProgram, TensorMap.pipeMaps_eval, one ((AppendBlock.suffixMap _ _).eval _)]
  change (ShiftEnclosure.readAt (.here : Slot [RealNode.Vec 2] _) 1).eval
      (.cons (AppendBlock.blockData (ReductionScalarBudgets.prefixWidth s) w) .nil) o = _
  rw [ShiftEnclosure.readAt_eval, ShiftEnclosure.packedEntry]
  rfl

theorem budgetRowInput_eval (s : Layout n) (w : Tensor (ReductionScalarBudgets.Data s)) :
    (budgetRowInput s).eval (.cons w .nil) = .cons (budgetRowData s w) .nil := by
  unfold budgetRowInput
  rw [TensorMap.pipeMaps_eval, one ((AppendBlock.prefixMap _ 2).eval _), TensorMap.pipeMaps_eval,
    one ((ReductionScalarBudgets.shapeView s).eval _)]
  have h := ReductionScalarBudgets.shapeView_eval s w
  let v := ((AppendBlock.prefixMap (ReductionScalarBudgets.prefixWidth s) 2).eval (.cons w .nil)).get .here
  change ((ReductionScalarBudgets.shapeView s).eval
    (.cons v .nil)).get .here = _ at h
  rw [h]
  rw [TensorMap.pipeMaps_eval, one ((ShapeCandidate.baseInput _).eval _),
    TensorMap.pipeMaps_eval, one ((RowActuators.rowInput _).eval _)]
  rfl

theorem budgetMeshRadiusProgram_eval (s : Layout n) (w : Tensor (ReductionScalarBudgets.Data s)) (o : Coord []) :
    ((budgetMeshRadiusProgram s).eval (.cons w .nil)).get .here o =
      finiteMeshRadius (ReductionScalars.shape s).rowShift.rows (budgetRowData s w) := by
  rw [budgetMeshRadiusProgram, TensorMap.pipeMaps_eval, budgetRowInput_eval]
  exact meshRadiusProgram_eval _ _ _

theorem budgetRowScale_eq (s : Layout n) (w : Tensor (ReductionScalarBudgets.Data s))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) C nE nM)
    (count : D.mesh.count = n) (B : ReductionEntries (parameters s)) :
    budgetRowScale s w = (ReductionScalarBudgets.decodedData s w reps D count B).cert.rowBound := rfl

theorem budgetRowBound_eq (s : Layout n) (w : Tensor (ReductionScalarBudgets.Data s))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) C nE nM)
    (count : D.mesh.count = n) (B : ReductionEntries (parameters s))
    (q : Fin (parameters s) → ℝ) :
    budgetRowBound s w = (ReductionScalarBudgets.decodedData s w reps D count B).cert.defectRowBound q := rfl

theorem budgetMesh_eq (s : Layout n) (w : Tensor (ReductionScalarBudgets.Data s))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) C nE nM)
    (count : D.mesh.count = n) (B : ReductionEntries (parameters s)) :
    CellMesh.decodeMesh (ReductionScalars.shape s).rowShift.mesh
      (RowFamily.meshData (ReductionScalars.shape s).rowShift.rows (budgetRowData s w)) =
      (ReductionScalarBudgets.decodedData s w reps D count B).mesh := by
  unfold budgetRowData
  rw [ReductionScalars.shapeData_eq]
  rfl

theorem budgetRows_eq (s : Layout n) (w : Tensor (ReductionScalarBudgets.Data s))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) C nE nM)
    (count : D.mesh.count = n) (B : ReductionEntries (parameters s)) :
    RowFamily.decodeRows (ReductionScalars.shape s).rowShift.rows (budgetRowData s w) =
      (ReductionScalarBudgets.decodedData s w reps D count B).rows := by
  unfold budgetRowData
  rw [ReductionScalars.shapeData_eq]
  rfl

theorem finiteMeshRadius_budget_eq (s : Layout n) (w : Tensor (ReductionScalarBudgets.Data s))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) C nE nM)
    (count : D.mesh.count = n) (B : ReductionEntries (parameters s)) :
    finiteMeshRadius (ReductionScalars.shape s).rowShift.rows (budgetRowData s w) =
      meshRadius (ReductionScalarBudgets.decodedData s w reps D count B).mesh := by
  rw [finiteMeshRadius_eq, budgetMesh_eq s w reps D count B]

end
end AlpogeBuckmaster.Translation.DefectRows
