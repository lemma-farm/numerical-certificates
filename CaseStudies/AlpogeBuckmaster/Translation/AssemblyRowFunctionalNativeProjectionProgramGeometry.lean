import Translation.AssemblyRowFunctionalNativeProjectionProgramViews

namespace AlpogeBuckmaster.Translation.AssemblyRows.ProjectionProgram

open NumericalCertificates Breakdown.CertCell
open CellCalculusRecord (FiniteLayout)
open private axis_eq from Translation.CellCalculusLayout
noncomputable section

variable {D : CellLayerData k C e m} {shift : RowShift.Layout n}

/-- Projection shapes are fixed by the static degree for the resolved label. -/
theorem projectedDegree_eq (l : FiniteLayout P shift k) (w : Tensor P)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count) (ι : ℤ × ℤ) (strain : Bool) :
    let K' : Fin n := K.cast (congrArg CellMesh.count same).symm
    let d := ((shift.mesh.cells K').degree ι).2
    AssemblyCellBlocks.projectedDegree (l.decodeWithPins w D same) K ι strain =
      if strain then d else d - 1 := by
  intro K' d
  have h := ((l.fields w D same).toPaper_at (l.withCharges w D same) same K).1
  change ((l.decodeWithPins w D same).layouts K) = l.toLayout.layouts w K' at h
  unfold AssemblyCellBlocks.projectedDegree
  rw [h]
  rfl

private theorem boxTransport {M N : CellMesh} (same : M = N) (K : Fin N.count) :
    M.box (K.cast (congrArg CellMesh.count same).symm) = N.box K := by
  subst N
  rfl

private theorem axis_congr (flag : Bool) (r r' : ℝ) (eq : r = r')
    (h : r = 0 ↔ flag = true) : flag = decide (r' = 0) := by
  subst r'
  cases flag <;> simp_all

/-- The compiled axis tag comes from the checked row mesh of the same candidate. -/
theorem recordAxis_eq (l : FiniteLayout P shift k) (w : Tensor P)
    (row : (RowShift.certificate shift).witness) (rowEq : row.val = l.toLayout.rowData w)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count) :
    let K' : Fin n := K.cast (congrArg CellMesh.count same).symm
    (shift.mesh.cells K').axis = decide ((D.mesh.box K).r₁ = 0) := by
  intro K'
  have box : (l.toLayout.mesh w).box K' = D.mesh.box K := by
    exact boxTransport same K
  have rEq : ((CellCalculusLayout.mesh shift row.val).box K').r₁ = (D.mesh.box K).r₁ :=
    (congrArg (fun data => ((CellCalculusLayout.mesh shift data).box K').r₁) rowEq).trans
      (congrArg (fun box => box.r₁) box)
  exact axis_congr _ _ _ rEq (axis_eq shift row K')

end
end AlpogeBuckmaster.Translation.AssemblyRows.ProjectionProgram
