import Translation.AssemblyCellLayerTail
import Translation.AssemblyRowBand

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks
open Breakdown.CertCell Breakdown.CertCell.Assembly MeasureTheory Classical
open Breakdown.CellCert.CellAnalysis
open AssemblyRows AssemblyElimination
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
variable {A : AssemblyEntry D R} {degree : Fin D.mesh.count → ℕ}

/-- Build the bulk source for the resolved row projection from the same model
and test coefficients as the band check. -/
def tailSourcePoly (degrees : CrossDegreeBounds A degree) (K : Fin D.mesh.count)
    (i : Fin (A.blocks K).rowCount) (ι : D.mesh.resolved K) (j : Fin 12) : CellPoly :=
  let coeff := rowCrossCoefficients degrees K i ι.1 (Finset.mem_union_right _ ι.2) j
  if (D.mesh.box K).IsAxis then ofCoeff coeff else ofCoeff (mulRadius (D.mesh.box K) coeff)

theorem tailSourcePoly_eval (degrees : CrossDegreeBounds A degree) (mesh : IsCellMesh D.mesh)
    (K : Fin D.mesh.count) (i : Fin (A.blocks K).rowCount) (ι : D.mesh.resolved K) (j : Fin 12)
    (p : ℝ × ℝ) (hp : p ∈ (D.mesh.box K).rect) :
    (tailSourcePoly degrees K i ι j).eval (D.mesh.box K) p =
      (bulkRadius (D.mesh.box K) p : ℂ) * rowCrossTest D K (A.blocks K) i ι.1 p j := by
  unfold tailSourcePoly bulkRadius
  split_ifs with axis
  · rw [ofCoeff_eval, rowCrossCoefficients_eval degrees mesh K i ι.1 _ p hp j]
    simp
  · rw [ofCoeff_eval, eval_mulRadius _ (mesh.box_valid K),
      rowCrossCoefficients_eval degrees mesh K i ι.1 _ p hp j]

theorem tailSourcePoly_ae (degrees : CrossDegreeBounds A degree) (mesh : IsCellMesh D.mesh)
    (K : Fin D.mesh.count) (i : Fin (A.blocks K).rowCount) (ι : D.mesh.resolved K) (j : Fin 12) :
    (tailSourcePoly degrees K i ι j).eval (D.mesh.box K) =ᵐ[volume.restrict (D.mesh.box K).rect]
      (fun p => (CellScalars.rHat (D.mesh.box K) p : ℂ) * rowCrossTest D K (A.blocks K) i ι.1 p j) := by
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc :
    MeasurableSet (D.mesh.box K).rect), ae_radial_ne_zero (D.mesh.box K)] with p hp hn
  rw [tailSourcePoly_eval degrees mesh K i ι j p hp]
  by_cases h : (D.mesh.box K).r₁ = 0 <;>
    simp [bulkRadius, CellBox.IsAxis, CellScalars.rHat, CellBox.lineWeight, h, hn]

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks
