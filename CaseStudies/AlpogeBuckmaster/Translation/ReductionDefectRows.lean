import Translation.DefectRowsNormalized
import Translation.ReductionDefectEnergy

namespace AlpogeBuckmaster.Translation.ReductionDefectEnergy
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CellReduction.Instantiation
open Breakdown.CellLayerSystem
open ReductionAdjoint (Layout parameters)
open AdjointDefectEnclosure (sampleArgs)
open MeasureTheory
noncomputable section

/-- Read the actual defect evaluator on the budget candidate's shared prefix. -/
def evaluatedDefect (s : Layout n) (eval : Eval s) (w : Tensor (Data s))
    (q : Fin (parameters s) → ℝ) (σ : ℝ) (y : Space) : Space :=
  WithLp.toLp 2 (fun i => (eval.eval (sampleArgs (baseData s w) q σ y)).get .here (vecCoord i))

theorem evaluatedDefect_measurable (s : Layout n) (eval : Eval s) (w : Tensor (Data s))
    (q : Fin (parameters s) → ℝ) :
    Measurable fun p : ℝ × Space => evaluatedDefect s eval w q p.1 p.2 :=
  AdjointDefectEnclosure.vectorProgram_measurable eval (baseData s w) q

/-- The normalized row clause on the same decoded data as the defect-energy
enclosure. The tests use the actual finite defect evaluator and cell generators. -/
theorem defect_rows_of_normalized_witness (s : Layout n) (eval : Eval s)
    (w : (certificate s eval).witness)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) C nE nM)
    (count : D.mesh.count = n) (B : ReductionEntries (parameters s)) :
    let E := ReductionScalarBudgets.decodedData s (baseData s w.val) reps D count B
    Instance.IsRowInstance E τ →
    Evaluates s eval w.val E.cert →
    DefectRows.NormalizedChecks E (evaluatedDefect s eval w.val) degree →
    ∀ q ∈ E.cert.params, E.cert.rows (E.cert.defect q) ≤ E.cert.defectRowBound q := by
  intro E rows evaluation checks
  apply checks.sound rows (fun q _ => evaluatedDefect_measurable s eval w.val q)
  intro q hq σ hσ
  exact Filter.EventuallyEq.symm (evaluation q hq σ hσ)

end
end AlpogeBuckmaster.Translation.ReductionDefectEnergy
