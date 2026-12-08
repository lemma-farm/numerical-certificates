import Certificate.RealRowGramReduction
import Translation.RealRowGramProgramAnalytic
import Translation.DefectRowsSharedInputs

namespace AlpogeBuckmaster.Translation.RealRowGramProgram
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.CellReduction.Instantiation
open ReductionAdjoint (Layout parameters)
noncomputable section

set_option maxHeartbeats 1000000 in
/-- Replay on the actual installed row and mesh data, with no separately
supplied matrix or row-numbering witness. -/
theorem reductionGram_eval (s : Layout n) (w : (ReductionScalarBudgets.certificate s).witness)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) C nE nM)
    (count : D.mesh.count = n) (B : ReductionEntries (parameters s))
    (i j : Fin (rows (ReductionScalars.shape s).rowShift.rows)) :
    let E := ReductionScalarBudgets.decodedData s w.val reps D count B
    ((reductionGram s).eval (.cons w.val .nil)).get .here (pairCoord i j) =
      E.rows.fieldPairingMatrix E.mesh.box E.azimuthOrder i j := by
  dsimp only
  rw [reductionGram, TensorMap.pipeMaps_eval, DefectRows.budgetRowInput_eval]
  let l := (ReductionScalars.shape s).rowShift.rows
  have h := gram_eval l (DefectRows.budgetRowWitness s w) i j
  rw [DefectRows.budgetRowWitness_value] at h
  unfold DefectRows.budgetRowData at h ⊢
  rw [ReductionScalars.shapeData_eq] at h ⊢
  exact h

end
end AlpogeBuckmaster.Translation.RealRowGramProgram
