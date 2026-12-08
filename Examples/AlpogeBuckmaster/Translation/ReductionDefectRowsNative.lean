import Translation.ReductionDefectRowsNativeInputs

namespace AlpogeBuckmaster.Translation.ReductionDefectRowsPacked
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.CellReduction.Instantiation
open ReductionAdjoint (Layout)
open ReductionDefectEnergy (parameters evaluatedDefect)
open private nativeLinked nativeRange from Translation.ReductionDefectRowsNativeInputs
noncomputable section

attribute [local irreducible] parentWitness ReductionDefectPairing.baseWitness nativeLayout certificate
  DefectRowsPacked.checks DefectRowsPacked.query

set_option maxHeartbeats 500000 in
/-- Read the finite normalized row enclosure from a passing native candidate. -/
def nativeNormalizedChecks (s : Layout n) (eval : ReductionDefectEnergy.Eval s)
    (degree terms : ℕ) (w : (nativeCertificate s eval degree terms).witness)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) C nE nM)
    (count : D.mesh.count = n) (B : ReductionEntries (parameters s)) :
    let original := parentWitness s eval degree terms (nativeLayout s eval) w
    let u := (ReductionDefectPairing.baseWitness s eval degree original).val
    let E := ReductionScalarBudgets.decodedData s (ReductionDefectEnergy.baseData s u) reps D count B
    Instance.IsRowInstance E τ → DefectRows.NormalizedChecks E (evaluatedDefect s eval u) terms :=
  let parent := parentWitness s eval degree terms (nativeLayout s eval) w
  let energy := ReductionDefectPairing.baseWitness s eval degree parent
  let u := energy.val
  let a := ReductionDefectEnergy.baseData s u
  let E := ReductionScalarBudgets.decodedData s a reps D count B
  fun valid =>
    let v : (certificate s eval degree terms (nativeLayout s eval)).witness := w
    DefectRowsPacked.normalizedChecks_of_pass (P := ReductionScalarBudgets.Data s)
      (D := E) (defect := evaluatedDefect s eval u) (terms := terms) (nativeLayout s eval) a
      (blockData (rows := rowCount s) (terms := terms) s degree w.val)
      (nativeLinked s eval degree parent reps D count B valid)
      (ReductionDefectEnergy.parameter s u) (nativeRange s eval energy reps D count B)
      (fun x z t y ε positive time =>
        residuals (rows := rowCount s) s eval degree terms (nativeLayout s eval) v x z t y ε positive time)

set_option maxHeartbeats 350000 in
/-- A passing cumulative candidate proves the normalized defect row clause for
its physical defect wherever the packed derivative evaluator agrees almost everywhere. -/
theorem defect_rows_of_native_witness (s : Layout n) (eval : ReductionDefectEnergy.Eval s)
    (degree terms : ℕ) (w : (nativeCertificate s eval degree terms).witness)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) C nE nM)
    (count : D.mesh.count = n) (B : ReductionEntries (parameters s)) :
    let original := parentWitness s eval degree terms (nativeLayout s eval) w
    let u := (ReductionDefectPairing.baseWitness s eval degree original).val
    let E := ReductionScalarBudgets.decodedData s (ReductionDefectEnergy.baseData s u) reps D count B
    Instance.IsRowInstance E τ →
    ReductionDefectEnergy.Evaluates s eval u E.cert →
    ∀ q ∈ E.cert.params, E.cert.rows (E.cert.defect q) ≤ E.cert.defectRowBound q := by
  intro original u E rows corresponds
  have checks := nativeNormalizedChecks s eval degree terms w reps D count B rows
  apply checks.sound rows (fun q _ => ReductionDefectEnergy.evaluatedDefect_measurable s eval u q)
  intro q hq t ht
  exact Filter.EventuallyEq.symm (corresponds q hq t ht)

end
end AlpogeBuckmaster.Translation.ReductionDefectRowsPacked
