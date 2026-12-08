import Translation.AssemblyEntryChecksNativeBlockSources
import Translation.AssemblyEntryChecksNativeScalarMaps

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly
open Breakdown.CellCert.CellAnalysis (CellBox)
open CellCalculusRecord (FiniteLayout)
open AssemblyCellBlocks AssemblyCellBlocks.Packed
open CellReductionCredit (constant scalarAt scalarAt_eval constant_eval)
open TreeCandidate.Packed (realMatrix)
open private axis_eq from Translation.CellCalculusLayout

noncomputable section

variable {D : CellLayerData k C e m} {R : CellCalculusEntry D}
    (L : Axes D R) (block : Values P (CVec (width L)))

private def tailBudgetSlot (K : Fin D.mesh.count) (ι : Label) (j : Fin 8) : Values P R0 :=
  if h : ι ∈ (L.cell K).modes then
    CellReductionPivot.entry (block.pipeMaps (realMatrix (blockFieldOffset L K 12)))
      ((L.cell K).modeIndex ⟨ι,h⟩) j
  else constant 0

private theorem tailBudgetSlot_eval (c : ∀ K, Codes (L.cell K)) (w : Tensor P)
    (K : Fin D.mesh.count) (ι : Label) (j : Fin 8) :
    scalarAt (tailBudgetSlot L block K ι j) w =
      realColumn (L.cell K) (tables L c block w K).tailBudget j ι := by
  by_cases h : ι ∈ (L.cell K).modes
  · rw [tailBudgetSlot, dite_eq_left h, CellReductionPivot.entry_eval, realColumn,
      CellAxes.lookup_of_mem _ _ _ h]
    rw [← show read (block.pipeMaps (realMatrix (blockFieldOffset L K 12))) w =
      ((block.pipeMaps (realMatrix (blockFieldOffset L K 12))).eval (.cons w .nil)).get .here from rfl,
      read_pipeMaps]
    rfl
  · rw [tailBudgetSlot, dite_eq_right h, constant_eval, realColumn, CellAxes.lookup_of_not_mem _ _ _ h]
    exact Int.cast_zero

/-- Read the eight per-mode budget entries in native column order. -/
def tailBudgetView (K : Fin D.mesh.count) (ι : Label) :
    TensorMap [P] [R0,R0,R0,R0,R0,R0,R0,R0] :=
  let f := tailBudgetSlot L block K ι
  (f 0).pairMaps ((f 1).pairMaps ((f 2).pairMaps ((f 3).pairMaps
    ((f 4).pairMaps ((f 5).pairMaps ((f 6).pairMaps (f 7)))))))

theorem tailBudgetView_eval (c : ∀ K, Codes (L.cell K)) (w : Tensor P)
    (K : Fin D.mesh.count) (ι : Label) :
    let b := budget L (tables L c block w) K ι
    (tailBudgetView L block K ι).eval (.cons w .nil) =
      .cons (fun _ => b.curlAbsorb) (.cons (fun _ => b.gradAbsorb)
        (.cons (fun _ => b.velAbsorb) (.cons (fun _ => b.gradPotential)
          (.cons (fun _ => b.velPotential) (.cons (fun _ => b.gradLeak)
            (.cons (fun _ => b.velLeak) (.cons (fun _ => b.globalLeak) .nil))))))) := by
  simp only [tailBudgetView, TensorMap.pairMaps_eval, scalarAt_eval, tailBudgetSlot_eval L block c,
    Tuple.append, budget]

/-- Read the potential, pairing and row strain costs, then the potential and row velocity
costs and the potential curl cost. -/
def tailCostsView (K : Fin D.mesh.count) (ι : Label) : TensorMap [P] [R0,R0,R0,R0,R0,R0] :=
  let f := modeCostView L block K ι
  (f 3).pairMaps ((f 6).pairMaps ((f 7).pairMaps ((f 4).pairMaps ((f 8).pairMaps (f 5)))))

theorem tailCostsView_eval (c : ∀ K, Codes (L.cell K)) (w : Tensor P)
    (actuator : Fin D.mesh.count → ℕ → ℝ → Breakdown.Space → Breakdown.Space)
    (K : Fin D.mesh.count) (ι : Label) :
    let b := decodeBlocks L (tables L c block w) actuator K
    (tailCostsView L block K ι).eval (.cons w .nil) =
      .cons (fun _ => b.potentialStrainCost ι) (.cons (fun _ => b.pairingStrainCost ι)
        (.cons (fun _ => b.rowStrainCost ι) (.cons (fun _ => b.potentialVelCost ι)
          (.cons (fun _ => b.rowVelCost ι) (.cons (fun _ => b.potentialCurlCost ι) .nil))))) := by
  simp only [tailCostsView, TensorMap.pairMaps_eval, scalarAt_eval, modeCostView_eval L block c,
    Tuple.append]
  rfl

variable {shift : RowShift.Layout n} (l : FiniteLayout P shift k)

private def tailFloorSlot (K : Fin n) (ι : Label) (j : Fin 5) : Values P R0 :=
  if h : WeightEnclosure.labelRepresentative ι ∈
      (shift.mesh.cells K).resolved.image WeightEnclosure.labelRepresentative then
    (l.floors K ⟨_,h⟩).pipeMaps (vectorEntry j)
  else constant 0

private theorem tailFloorSlot_eval (w : Tensor P) (K : Fin n) (ι : Label) (j : Fin 5) :
    scalarAt (tailFloorSlot l K ι j) w = CellLeaf.floorVector l.leaf w K ι (vecCoord j) := by
  by_cases h : WeightEnclosure.labelRepresentative ι ∈
      (shift.mesh.cells K).resolved.image WeightEnclosure.labelRepresentative
  · rw [tailFloorSlot, dite_eq_left h, CellLeaf.floorVector, FiniteLayout.leaf, dite_eq_left h]
    change read ((l.floors K ⟨_,h⟩).pipeMaps (vectorEntry j)) w (fun o => o.elim0) = _
    rw [read_pipeMaps, vectorEntry_eval]
    rfl
  · rw [tailFloorSlot, dite_eq_right h, constant_eval, CellLeaf.floorVector, FiniteLayout.leaf, dite_eq_right h]
    exact Int.cast_zero

def tailFloorView (K : Fin n) (ι : Label) : TensorMap [P] [R0,R0] :=
  (tailFloorSlot l K ι 0).pairMaps (tailFloorSlot l K ι 1)

theorem tailFloorView_eval (w : Tensor P) (D' : CellLayerData k C e m)
    (same : l.toLayout.mesh w = D'.mesh) (K : Fin D'.mesh.count) (ι : Label) :
    let K' : Fin n := K.cast (congrArg CellMesh.count same).symm
    let leaves := (l.decodeWithPins w D' same).leaves K
    (tailFloorView l K' ι).eval (.cons w .nil) =
      .cons (fun _ => leaves.hessFloor ι) (.cons (fun _ => leaves.curlHessFloor ι) .nil) := by
  intro K' leaves
  have h : leaves = CellLeaf.decode l.leaf w K' :=
    ((l.fields w D' same).toPaper_at (l.withCharges w D' same) same K).2.1
  rw [h]
  simp only [tailFloorView, TensorMap.pairMaps_eval, scalarAt_eval, tailFloorSlot_eval, Tuple.append,
    CellLeaf.decode]

private theorem tailBox_eq {M N : CellMesh} (same : M = N) (K : Fin N.count) :
    M.box (K.cast (congrArg CellMesh.count same).symm) = N.box K := by
  subst N
  rfl

theorem tailWallView_eval (w : Tensor P) (D' : CellLayerData k C e m)
    (same : l.toLayout.mesh w = D'.mesh) (K : Fin D'.mesh.count) :
    let K' : Fin n := K.cast (congrArg CellMesh.count same).symm
    let b := D'.mesh.box K
    (l.toLayout.endpoints K').eval (.cons w .nil) =
      .cons (fun _ => b.r₁) (.cons (fun _ => b.r₂) (.cons (fun _ => b.z₁) (.cons (fun _ => b.z₂) .nil))) := by
  intro K' b
  let pack (B : CellBox) : Tuple Tensor [R0,R0,R0,R0] :=
    .cons (fun _ => B.r₁) (.cons (fun _ => B.r₂) (.cons (fun _ => B.z₁) (.cons (fun _ => B.z₂) .nil)))
  exact (l.toLayout.endpoints_eq w K').trans (congrArg pack (tailBox_eq same K))

theorem tailAxisView_eq (w : Tensor P) (D' : CellLayerData k C e m)
    (same : l.toLayout.mesh w = D'.mesh) (K : Fin D'.mesh.count)
    (u : (RowShift.certificate shift).witness) (hu : u.val = l.toLayout.rowData w) :
    let J : Fin n := K.cast (congrArg CellMesh.count same).symm
    (shift.mesh.cells J).axis = true ↔ (D'.mesh.box K).IsAxis := by
  intro J
  have h := axis_eq shift u J
  rw [hu] at h
  have hb : ((l.toLayout.mesh w).box J).r₁ = (D'.mesh.box K).r₁ :=
    congrArg CellBox.r₁ (tailBox_eq same K)
  change ((l.toLayout.mesh w).box J).r₁ = 0 ↔ _ at h
  rw [hb] at h
  exact h.symm

theorem tailDegree_eq (w : Tensor P) (D' : CellLayerData k C e m)
    (same : l.toLayout.mesh w = D'.mesh) (K : Fin D'.mesh.count) (ι : Label) :
    let J : Fin n := K.cast (congrArg CellMesh.count same).symm
    (((l.decodeWithPins w D' same).layouts K).layout ι).degCoef = ((shift.mesh.cells J).degree ι).2 :=
  congrArg (fun a : CellModeLayouts => (a.layout ι).degCoef)
    ((l.fields w D' same).toPaper_at (l.withCharges w D' same) same K).1

end
end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
