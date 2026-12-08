import Translation.AssemblyRowFunctionalNativeBand
import Translation.AssemblyCellBlockPack

namespace AlpogeBuckmaster.Translation.AssemblyRows.NativeBand

open NumericalCertificates RealNode
open ComplexNode (CVec)
open TreeCandidate.Program (Values read read_pipeMaps)
open TreeCandidate.Packed (complexMatrix fieldOffset)
open AssemblyCellBlocks
open AssemblyCellBlocks.Packed (Codes width tables polynomialBlock)
open AssemblyElimination (Coeff)
open Breakdown.CertCell
open private fields cellTables from Translation.AssemblyCellBlockPack
open private coefficientCoord from Translation.AssemblyCellBlocks

noncomputable section

private def sliceOffset (offset rows d : ℕ) (mode : Fin labels) (i : Fin rows) (j : Fin 12) : ℕ :=
  offset + ((mode.val * rows + i.val) * 12 + j.val) * (d+1) * (d+1)

private theorem slice_eq {total labels rows d : ℕ} (offset : ℕ) (w : Tensor (CVec total))
    (mode : Fin labels) (i : Fin rows) (j : Fin 12) (p q : Fin (d+1)) :
    read (complexMatrix (sliceOffset offset rows d mode i j)) w (pairCoord p q) =
      read (polynomialBlock offset) w (coefficientCoord mode i j p q) := by
  let n : ℤ := (d+1 : ℕ)
  let a : ℤ := (sliceOffset offset rows d mode i j : ℤ) + (p.val : ℤ) * n + q.val
  let b : ℤ := offset + ((((mode.val : ℤ) * rows + i.val) * 12 + j.val) * n + p.val) * n + q.val
  have h : a = b := by
    dsimp only [a, b, n, sliceOffset]
    push_cast
    ring
  let mask (x y : ℤ) : ℂ := (((if x - y = 0 then 1 else 0 : ℤ) : ℝ) : ℂ)
  change (∑ u : Coord [total], mask (u 0).val a * w u) =
    (∑ u : Coord [total], mask (u 0).val b * w u)
  rw [h]

private def zeroTable (P : TensorTy) (d : ℕ) : Coefficients P d :=
  tensorMap [_w] =>
    letTensor zero : CoefficientTable d := ∑ᵀ (i,j) over [] => 0;
    yieldTensors [zero]

/-- Address a two-axis row band slice directly from fixed finite axes. -/
def packedBandSlotFor (cell : Fin n → CellAxes)
    (view : Values P (CVec (((List.finRange n).map fun K => (fields (cell K)).sum).sum)))
    (K : Fin n) (i : Fin (cell K).rows) (label : Label) (j : Fin 12) :
    Coefficients P (cell K).degree :=
  if h : label ∈ (cell K).modes then
    let start := (((List.finRange n).take K.val).map fun c => (fields (cell c)).sum).sum
    let address := fieldOffset start (fields (cell K)) 10
    view.pipeMaps (complexMatrix (sliceOffset address (cell K).rows (cell K).degree
      ((cell K).modeIndex ⟨label, h⟩) i j))
  else zeroTable P (cell K).degree

variable {D : CellLayerData k C e m} {R : CellCalculus.CellCalculusEntry D}

/-- Address a two-axis coefficient slice in field 10 of the same packed assembly table. -/
def packedBandSlot (L : Axes D R) (view : Values P (CVec (width L))) (K : Fin D.mesh.count)
    (i : Fin (L.cell K).rows) (label : Label) (j : Fin 12) : Coefficients P (L.cell K).degree :=
  packedBandSlotFor L.cell view K i label j

theorem packedBandSlot_read (L : Axes D R) (c : ∀ K, Codes (L.cell K))
    (view : Values P (CVec (width L))) (w : Tensor P) (K : Fin D.mesh.count)
    (i : Fin (L.cell K).rows) (label : Label) (j : Fin 12) :
    tableCoeff (read (packedBandSlot L view K i label j) w) =
      coefficients (L.cell K) (tables L c view w K).rowBand label i j := by
  funext p q
  by_cases h : label ∈ (L.cell K).modes
  · simp only [packedBandSlot, packedBandSlotFor, dite_eq_left h, tableCoeff,
      coefficients, CellAxes.lookup_of_mem _ _ _ h, tables, cellTables]
    let start := (((List.finRange D.mesh.count).take K.val).map fun c => (fields (L.cell c)).sum).sum
    let address := fieldOffset start (fields (L.cell K)) 10
    let mode := (L.cell K).modeIndex ⟨label, h⟩
    let kernel : Values (CVec (width L)) (CoefficientTable (L.cell K).degree) :=
      complexMatrix (sliceOffset address (L.cell K).rows (L.cell K).degree mode i j)
    exact (congrFun (read_pipeMaps view kernel w) (pairCoord p q)).trans
      (slice_eq address (read view w) mode i j p q)
  · rw [coefficients_of_not_mem _ _ _ h]
    simp only [packedBandSlot, packedBandSlotFor, dite_eq_right h, tableCoeff]
    rfl

end
end AlpogeBuckmaster.Translation.AssemblyRows.NativeBand
