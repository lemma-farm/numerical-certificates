import Translation.AssemblyRowFunctionalNativeProjectionProgramPackedBulk

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed

open NumericalCertificates Breakdown.CertCell ComplexNode
open CellCalculusRecord (FiniteLayout)
open InstanceDataPins (Coefficients)
open TreeCandidate.Packed (fieldOffset)
open TreeCandidate.Program (read)
open AssemblyRows.ProjectionProgram
open private fields from Translation.AssemblyCellBlockPack
open private tailBlockOffset from Translation.AssemblyRowFunctionalNativeProjectionProgramPackedBulk
open private columnSquare from Certificate.AssemblyRowFunctionalNativeProjectionProgramBulk
noncomputable section

private def staticTailBlockOffset (plan : CellPlan n) (vars : Fin n → ℕ) (K : Fin n) : ℕ :=
  let start := (((List.finRange n).take K.val).map fun i => (fields (plan.cell vars i)).sum).sum
  fieldOffset start (fields (plan.cell vars K)) 11

/-- Compile the raw gather using only the static cell plan and parent view. -/
def CellPlan.bulkMapFor (plan : CellPlan n) (vars : Fin n → ℕ)
    (view : TensorMap [P] [CVec (plan.width vars)])
    (K : Fin n) (i : Fin (plan.rows K)) (ι : plan.modes K) (j : Fin 12) :
    TensorMap [P] [Coefficients (plan.tailDegree K)] :=
  let d := plan.tailDegree K
  ((view.pipeMaps (polynomialBlock (staticTailBlockOffset plan vars K))).pipeMaps
    (lowSlice _ _ (d+1) d (plan.modeIndex K ι) i j)).pipeMaps (columnSquare d)

private theorem prefix_cast {n m : ℕ} (h : n = m) (f : Fin n → ℕ) (K : Fin m) :
    (((List.finRange m).take K.val).map fun i => f (i.cast h.symm)).sum =
      (((List.finRange n).take (K.cast h.symm).val).map f).sum := by
  subst m
  rfl

private theorem gather_cast {a b : ℕ} (h : a = b) (view : TensorMap [P] [CVec b])
    (o m r d : ℕ) (mode : Fin m) (i : Fin r) (j : Fin 12) :
    (((show TensorMap [P] [CVec a] from h.symm ▸ view).pipeMaps (polynomialBlock o)).pipeMaps
      (lowSlice m r (d+1) d mode i j)).pipeMaps (columnSquare d) =
    ((view.pipeMaps (polynomialBlock o)).pipeMaps
      (lowSlice m r (d+1) d mode i j)).pipeMaps (columnSquare d) := by
  subst a
  rfl

variable {D : CellLayerData k C e m} {shift : RowShift.Layout n}
variable (l : FiniteLayout P shift k) (w : Tensor P) (same : l.toLayout.mesh w = D.mesh)

/-- Static compilation selects exactly the decoder's bulk polynomial. -/
theorem CellPlan.bulkMapFor_eq (plan : CellPlan n) (codes : ∀ K, Codes (plan.cell l.rowCount K))
    (view : TensorMap [P] [CVec (plan.width l.rowCount)]) (K : Fin D.mesh.count)
    (i : Fin ((plan.axes l w D same).cell K).rows) (ι : ((plan.axes l w D same).cell K).modes)
    (j : Fin 12) :
    let K' : Fin n := K.cast (congrArg CellMesh.count same).symm
    referenceTablePoly (plan.tailDegree K') (read (plan.bulkMapFor l.rowCount view K' i ι j) w) =
      tailPoly (plan.axes l w D same) (plan.tables l w D same codes view) K i ι.val j := by
  intro K'
  have selected := Packed.bulkMapFor_eq (plan.axes l w D same)
    (fun K => codes (K.cast (congrArg CellMesh.count same).symm))
    ((plan.width_axes l w D same).symm ▸ view) w K i ι j
  refine Eq.trans ?_ selected
  apply congrArg (referenceTablePoly (plan.tailDegree K'))
  apply congrArg (fun term => read term w)
  unfold CellPlan.bulkMapFor Packed.bulkMapFor
  have off : tailBlockOffset (plan.axes l w D same) K = staticTailBlockOffset plan l.rowCount K' := by
    unfold tailBlockOffset staticTailBlockOffset
    change fieldOffset (((List.finRange _).take K.val).map (fun K =>
      (fields (plan.cell l.rowCount (K.cast (congrArg CellMesh.count same).symm))).sum)).sum
      (fields (plan.cell l.rowCount K')) 11 = _
    exact congrArg (fun start => fieldOffset start (fields (plan.cell l.rowCount K')) 11)
      (prefix_cast (show n = D.mesh.count from congrArg CellMesh.count same)
        (fun x => (fields (plan.cell l.rowCount x)).sum) K)
  rw [off]
  symm
  exact gather_cast (plan.width_axes l w D same) view _ _ _ _ (plan.modeIndex K' ι) i j

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
