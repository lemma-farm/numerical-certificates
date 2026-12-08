import Translation.AssemblyEliminationTopSlots

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates ComplexNode TreeCandidate.Program CellPolynomials AssemblyElimination Matrix
open Breakdown.CertCell CellCalculus CellCalculusRecord Assembly
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open private topWeight cellTopWeight from Translation.AssemblyEliminationTop
open private topSlot datumTop nativeTopSlot from Translation.AssemblyEliminationTopViews
open private paperTopSlot topSlot_at from Translation.AssemblyEliminationTopSlots
noncomputable section

set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 1400000

set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh
  CellCalculusLayout.layout CellCalculusLayout.modeLayout CellMesh.decodeMesh
  FiniteLayout.withCharges FiniteLayout.decodeWithPins FiniteLayout.fields FiniteLayout.decode
  CellCalculusRecord.withPinProfiles CellCalculusRecord.Fields.toPaper
  CellCalculusRecord.Layout.layouts CellCalculusLayout.modeLayouts
private def topValueOf (B : CellBox) (allowed : Label → ℝ) (a : Option (Label × (ℕ × Bool))) : ℂ :=
  match a with
  | none => 0
  | some (ι,Q,radial) => ((allowed ι / (if radial then radialEigen B Q else heightEigen B Q) : ℝ) : ℂ)

private theorem topWeight_of_slot {D : CellLayerData k C e m} {R : CellCalculusEntry D} (K : Fin D.mesh.count)
    (ι : D.mesh.resolved K) (a : ((R.layouts K).layout ι.val).Datum) :
    topWeight (R := R) K ι a =
      match datumTop ((R.layouts K).layout ι.val) a with
      | none => 0
      | some (q,radial) =>
        (if radial then radialEigen (D.mesh.box K) q else heightEigen (D.mesh.box K) q)⁻¹ := by
  cases a with
  | inr _ => rfl
  | inl y =>
    rcases y with ⟨c,b₀,b,x,z⟩
    simp only [topWeight, datumTop, topSlot]
    split_ifs <;> rfl

private theorem canonicalTop_apply {D : CellLayerData k C e m} {R : CellCalculusEntry D} (K : Fin D.mesh.count)
    (B : Label → TailBand.TailBudget) (i j : CellVars D R K) :
    canonicalTop K B i j =
      if i = j then topValueOf (D.mesh.box K) (fun ι => (B ι).velCharge) (paperTopSlot D R K i) else 0 := by
  classical
  unfold canonicalTop
  rw [Matrix.sum_apply]
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl]
    cases i with
    | inr q =>
      change _ = 0
      apply Finset.sum_eq_zero
      intro ι h
      simp [canonicalTopBlock, h, topBlock, cellTopWeight]
    | inl q =>
      cases q with
      | inr m =>
        change _ = 0
        apply Finset.sum_eq_zero
        intro ι h
        simp [canonicalTopBlock, h, topBlock, cellTopWeight]
      | inl a =>
        obtain ⟨κ,a⟩ := a
        rw [Finset.sum_eq_single κ.val]
        · simp only [canonicalTopBlock, dite_eq_left κ.property, Matrix.smul_apply,
            topBlock, Matrix.diagonal_apply_eq, cellTopWeight]
          rw [topWeight_of_slot]
          unfold paperTopSlot
          cases h : datumTop ((R.layouts K).layout κ.val) a with
          | none => simp [topValueOf, h]
          | some slot =>
            obtain ⟨q,radial⟩ := slot
            simp [topValueOf, h, div_eq_mul_inv, Complex.ofReal_inv]
        · intro ι h neq
          have ne : κ ≠ ⟨ι,h⟩ := fun q => neq (congrArg Subtype.val q).symm
          simp [canonicalTopBlock, h, topBlock, cellTopWeight, ne]
        · exact fun h => (h κ.property).elim
  · rw [ite_eq_right e]
    apply Finset.sum_eq_zero
    intro ι h
    simp [canonicalTopBlock, h, topBlock, Matrix.diagonal_apply_ne, e]

theorem CellPlan.topView_at {s : RowShift.Layout n} (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) (p : CellPlan n)
    (v : p.Inputs P l.rowCount k) (K : Fin D.mesh.count)
    (i j : Fin (l.rowCount (K.cast (congrArg CellMesh.count same).symm))) :
    let idx : Fin n := K.cast (congrArg CellMesh.count same).symm
    let L := p.axes l w D same
    let W := v.blockTables l w D same
    TreeCandidate.Program.read (p.topView l v idx) w (pairCoord i j) =
      canonicalTop (D := l.withCharges w D same) (R := l.decodeWithPins w D same) K (budget L W K) ((L.var K).symm i) ((L.var K).symm j) := by
  intro idx L W
  rw [CellPlan.topView, matrixEntries_at, canonicalTop_apply]
  by_cases eq : i = j
  · subst j
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have slot := topSlot_at l w D same K i
    change nativeTopSlot l idx ((l.cellRow idx).symm i) =
      paperTopSlot (l.withCharges w D same) (l.decodeWithPins w D same) K ((L.var K).symm i) at slot
    rw [← slot]
    cases h : nativeTopSlot l idx ((l.cellRow idx).symm i) with
    | none => exact AssemblyGamma.NativeTensor.zero_eval _ _
    | some z =>
      obtain ⟨ι,Q,radial⟩ := z
      exact topChargeView_at l w D same p v K ι Q radial _
  · rw [ite_eq_right eq, ite_eq_right (fun h => eq ((L.var K).symm.injective h))]
    exact AssemblyGamma.NativeTensor.zero_eval _ _

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
