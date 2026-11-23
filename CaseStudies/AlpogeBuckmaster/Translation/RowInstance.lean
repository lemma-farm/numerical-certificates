import Certificate.RowInstance
import Translation.RowShift

namespace AlpogeBuckmaster.Translation.RowInstance
open NumericalCertificates Breakdown.CertCell
noncomputable section

def rowShiftWitness (s : RowShift.Layout n) (w : (certificate s).witness) :
    (RowShift.certificate s).witness := by
  refine ⟨w.val, fun xs hp => ?_⟩
  have h := w.property xs hp
  simp only [certificate, Region.inter_mem] at h
  exact h.1

attribute [local irreducible] Region.Mem

private def boundWitness (s : RowShift.Layout n) (w : (certificate s).witness) :
    (scalarChecksCertificate [rowBoundGe]).witness := by
  let shift := RowShift.shiftData s w.val
  refine ⟨ShiftEnclosure.scalarData s.shift shift, ?_⟩
  intro xs hp
  cases xs with | cons ε xs =>
  cases xs
  let ys : Tuple Tensor (ShiftEnclosure.Tests s.shift) := .cons ε
    (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) .nil))))
  let zs : Tuple Tensor (RowShift.Tests s) := .cons ε (.cons (fun _ => 0) (.cons (fun _ => 0)
    (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0)
      (.cons (fun _ => 0) (.cons (fun _ => 0) .nil)))))))
  have pre : (certificate s).premise.Mem w.val zs := by
    unfold Region.Mem at hp ⊢
    exact hp
  have h := w.property zs pre
  simp only [certificate, Region.inter_mem] at h
  have bound := h.2
  have pass : (ShiftEnclosure.block s.shift 0 (scalarChecksCertificate [rowBoundGe])).Mem shift ys := by
    unfold Region.Mem at bound ⊢
    dsimp only [rowBoundCheck] at bound
    rw [TensorMap.pipeMaps_eval] at bound
    exact bound
  exact ShiftEnclosure.block_mem s.shift 0 _ shift ys _ ε rfl pass

private def entry (s : RowShift.Layout n) (w : Tensor (RowShift.Data s)) (f : ScalarField) : ℝ :=
  ShiftEnclosure.packedEntry (RowShift.shiftData s w) 0 f.column

def weightCap (s : RowShift.Layout n) (w : Tensor (RowShift.Data s)) : ℝ :=
  entry s w .rowWeightMax

private theorem rowBound_ge (s : RowShift.Layout n) (w : (certificate s).witness) :
    weightCap s w.val ≤ entry s w.val .coercivity * (entry s w.val .rowBound)^2 := by
  apply sub_nonneg.mp
  apply (nonnegative_iff_positive_slack _).2
  intro ε hε
  let v := boundWitness s w
  have h := scalar_check v rowBoundGe (by simp) ε hε
  let env : Tuple Tensor [ScalarWitness, R0] := .cons v.val (.cons (fun _ => ε) .nil)
  let read (f : ScalarField) := (readField .here f).eval env
  have eval (f : ScalarField) (o : Coord []) : read f o = entry s w.val f :=
    (readField_eval _ _ f o).trans (ShiftEnclosure.scalarData_value s.shift _ f)
  change 0 < ∑ a : Coord [], ∑ b : Coord [], ∑ c : Coord [], ∑ _ : Coord [],
    (read .coercivity a * read .rowBound b ^ 2 - read .rowWeightMax c + ε) at h
  simpa [eval, Coord, weightCap] using h

def decodedMesh (s : RowShift.Layout n) (w : Tensor (RowShift.Data s)) : CellMesh :=
  CellMesh.decodeMesh s.rows.mesh (RowFamily.meshData s.rows (RowShift.rowData s w))

/-- Keep the ambient inputs while installing the row fields and scalars from
the packed candidate. The count equality transports the cell-indexed inputs. -/
def withRowData (s : RowShift.Layout n) (w : Tensor (RowShift.Data s))
    (D : CellLayerData s.shift.chart.parameters C nE nM) (meshCount : D.mesh.count = n) :
    CellLayerData s.shift.chart.parameters C nE nM :=
  let M := decodedMesh s w
  let rows := RowFamily.decodeRows s.rows (RowShift.rowData s w)
  let coercivity := entry s w .coercivity
  { D with
    cert := { D.cert with
      rowCount := Fintype.card (RowFamily.RowIndex s.rows)
      rowField := rows.rowFieldOf M.box s.rows.azimuthOrder
      rowWeight := rows.rowWeightOf coercivity
      rowBound := entry s w .rowBound }
    azimuthOrder := s.rows.azimuthOrder
    mesh := M
    rows := rows
    model := cast (congrArg ModelPolys meshCount) D.model
    modelErrors := cast (congrArg (fun m => Fin m → ModelErrors) meshCount) D.modelErrors
    charges := cast (congrArg (fun m => Option (Fin m) → ModeCharges) meshCount) D.charges
    pinValues := fun i => cast (congrArg CellMatField meshCount) (D.pinValues i)
    actuatorValues := fun i => cast (congrArg CellVecField meshCount) (D.actuatorValues i)
    coercivity := coercivity }

/-- The paper's full row instance follows on the candidate's mesh and scalar
block, including its inequality involving the decoded coercivity and cap. -/
theorem isRowInstance_of_witness (s : RowShift.Layout n) (w : (certificate s).witness)
    (D : CellLayerData s.shift.chart.parameters C nE nM) (meshCount : D.mesh.count = n) :
    Instance.IsRowInstance (withRowData s w.val D meshCount) (weightCap s w.val) := by
  let rows := rowShiftWitness s w
  let shifts := RowShift.shiftWitness s rows
  have pos : 0 < entry s w.val .coercivity := by
    have fixed := ShiftEnclosure.scalar_fixed s.shift shifts .coercivity 3 50 (by decide)
    change entry s w.val .coercivity = (3 : ℝ) / 50 at fixed
    rw [fixed]
    norm_num
  have nonneg : 0 ≤ entry s w.val .rowBound := by
    unfold entry
    rw [← ShiftEnclosure.scalarData_value s.shift]
    exact nonnegative_of_scalar_witness (ShiftEnclosure.scalarWitness s.shift shifts) .rowBound (by decide)
  refine ⟨RowShift.isRowValues_of_witness s rows, rfl, rfl, pos, nonneg, ?_⟩
  change weightCap s w.val / entry s w.val .coercivity ≤ (entry s w.val .rowBound)^2
  rw [div_le_iff₀ pos, mul_comm]
  exact rowBound_ge s w

end
end AlpogeBuckmaster.Translation.RowInstance
