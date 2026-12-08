import Translation.ReductionScalarsChecks

namespace AlpogeBuckmaster.Translation.ReductionScalars
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellReduction.Instantiation
open Breakdown.CellLayerSystem MeasureTheory
open ReductionAdjoint (Layout parameters)
open private installedNontriviality from Translation.CertificateScalarsIntegration
noncomputable section

attribute [local irreducible] Region.Mem

private theorem nontrivial_of_aligned (s : RowActuators.Layout n)
    (u : (CertificateScalars.certificate s).witness) (v : Tensor (ShapeCandidate.Data s))
    (same : u.val = v) (b : Tensor Nontriviality.Bounds)
    (pass : Nontriviality.Passes s.rowShift.shift b (CertificateScalars.shiftTable s v))
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) :
    let d := (CertificateScalars.installData s v D).cert
    ∀ q ∈ d.params, 4 * d.sizeBound ^ 2 / d.weight <
      (periodLIntegral (fun σ y => matSq (fderiv ℝ (d.profile q σ) y))).toReal := by
  subst v
  exact installedNontriviality s u D b pass

/-- The scalar checks and strict nontriviality test share the reduction prefix. -/
theorem nontrivial (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n) (B : ReductionEntries (parameters s)) :
    let d := (decodedData s w.val reps D count B).cert
    ∀ q ∈ d.params, 4 * d.sizeBound ^ 2 / d.weight <
      (periodLIntegral (fun σ y => matSq (fderiv ℝ (d.profile q σ) y))).toReal :=
  nontrivial_of_aligned (shape s) (scalarWitness s w) (shapeData s w.val) (scalarWitness_value s w)
    (CertificateScalarsSecants.bounds w.val) (secants s w) (coreData s w.val reps D count B)

end
end AlpogeBuckmaster.Translation.ReductionScalars
