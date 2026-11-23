import Translation.ReductionDefectPairing
import Translation.ReductionDefectRows

namespace AlpogeBuckmaster.Translation.ReductionDefectPairing
open Breakdown Breakdown.CertCell Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation
open ReductionAdjoint (Layout parameters)
open ReductionDefectEnergy (evaluatedDefect)
noncomputable section

/-- Read the normalized row clause after adding the actuator and adjoint pairing
checks to the same packed reduction candidate. -/
theorem defect_rows_of_normalized_witness (s : Layout n) (eval : ReductionDefectEnergy.Eval s)
    (degree : ℕ) (w : (certificate s eval degree).witness)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) C nE nM)
    (count : D.mesh.count = n) (B : ReductionEntries (parameters s)) :
    let u := (baseWitness s eval degree w).val
    let E := ReductionScalarBudgets.decodedData s (budgetWitness s eval degree w).val reps D count B
    Instance.IsRowInstance E τ →
    ReductionDefectEnergy.Evaluates s eval u E.cert →
    DefectRows.NormalizedChecks E (evaluatedDefect s eval u) rowDegree →
    ∀ q ∈ E.cert.params, E.cert.rows (E.cert.defect q) ≤ E.cert.defectRowBound q :=
  ReductionDefectEnergy.defect_rows_of_normalized_witness s eval (baseWitness s eval degree w) reps D count B

end
end AlpogeBuckmaster.Translation.ReductionDefectPairing
