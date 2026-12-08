import Translation.AssemblyRowFunctionalNativeProjectionProgramBulk
import Translation.AssemblyRowFunctionalNativeProjectionProgramViews
import Translation.AssemblyCellBlockPack

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed

open NumericalCertificates Breakdown.CertCell ComplexNode
open InstanceDataPins (Coefficients)
open TreeCandidate.Packed (fieldOffset)
open TreeCandidate.Program (read read_pipeMaps)
open AssemblyRows.ProjectionProgram
open private fields from Translation.AssemblyCellBlockPack
open private columnSquare from Certificate.AssemblyRowFunctionalNativeProjectionProgramBulk
open private columnSquare_at from Translation.AssemblyRowFunctionalNativeProjectionProgramBulk
open private AssemblyCellBlocks.Packed.readLow below from Translation.AssemblyRowFunctionalNativeProjection
noncomputable section

variable {D : CellLayerData k C e m} {R : CellCalculus.CellCalculusEntry D}

private def tailBlockOffset (L : Axes D R) (K : Fin D.mesh.count) : ℕ :=
  let start := (((List.finRange D.mesh.count).take K.val).map fun i => (fields (L.cell i)).sum).sum
  fieldOffset start (fields (L.cell K)) 11

/-- Gather the reference bulk coefficients from the actual row-tail field. -/
def bulkMapFor (L : Axes D R) (view : TensorMap [P] [CVec (width L)])
    (K : Fin D.mesh.count) (i : Fin (L.cell K).rows) (ι : (L.cell K).modes) (j : Fin 12) :
    TensorMap [P] [Coefficients (L.cell K).tailDegree] :=
  let d := (L.cell K).tailDegree
  ((view.pipeMaps (polynomialBlock (tailBlockOffset L K))).pipeMaps
    (lowSlice _ _ (d+1) d ((L.cell K).modeIndex ι) i j)).pipeMaps (columnSquare d)

/-- The output of the native gather is exactly the decoder's bulk tail polynomial. -/
theorem bulkMapFor_eq (L : Axes D R) (codes : ∀ K, Codes (L.cell K))
    (view : TensorMap [P] [CVec (width L)]) (w : Tensor P)
    (K : Fin D.mesh.count) (i : Fin (L.cell K).rows) (ι : (L.cell K).modes) (j : Fin 12) :
    referenceTablePoly (L.cell K).tailDegree (read (bulkMapFor L view K i ι j) w) =
      tailPoly L (tables L codes view w) K i ι.val j := by
  unfold referenceTablePoly tailPoly
  congr 1
  funext a b
  unfold bulkMapFor
  rw [read_pipeMaps, columnSquare_at, read_pipeMaps, lowSlice_at]
  unfold coefficients
  rw [CellAxes.lookup_of_mem _ _ _ ι.property]
  have hab : a.val < (L.cell K).tailDegree + 1 ∧ b.val < (L.cell K).tailDegree + 1 :=
    ⟨a.isLt, b.isLt⟩
  simp only [read_pipeMaps, AssemblyCellBlocks.Packed.readLow, dite_eq_left hab, below]
  rfl

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
