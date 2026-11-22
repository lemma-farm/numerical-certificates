import Auxiliary.ShiftMesh
import Claims

namespace AlpogeBuckmaster.Translation.ShiftEnclosure
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem MeasureTheory
noncomputable section

/-- All four shift limits in the authors' statement come from the scalar prefix
of the witness which also contains the knots and the two height tables. -/
def decodeShift (s : Layout) (w : Tensor (Data s)) : ShiftNumbers where
  centreSup := packedEntry w 0 ScalarField.centreSup.column
  centreGrad := packedEntry w 0 ScalarField.centreGrad.column
  boxSup := packedEntry w 0 ScalarField.boxSup.column
  boxGrad := packedEntry w 0 ScalarField.boxGrad.column

/-- The gradient clauses of ShiftNumbersBounded, with their respective time
and parameter quantifiers. Identifying the DSL endpoint evaluations with these
two profile differences is the remaining premise on the pointwise side. -/
theorem shift_gradient_clauses (s : Layout) (w : Tensor (Data s))
    (D : CellLayerData s.chart.parameters C nE nM)
    (P : CellReduction.Instantiation.ProfileShapeEntry s.chart.parameters)
    (pass : ∀ x, (certificate s).premise.Mem w x → (certificate s).conclusion.Mem w x)
    (centre : ∀ σ, SecantCheck s w (offCentre s) (fun x => P.field 0 σ x - D.given σ x))
    (box : ∀ q ∈ D.cert.params, ∀ σ,
      SecantCheck s w (offBox s) (fun x => P.field q σ x - P.field 0 σ x)) :
    (∀ σ, (∫⁻ y, ENNReal.ofReal (‖fderiv ℝ (fun x => P.field 0 σ x - D.given σ x) y‖^2)) ≤
      ENNReal.ofReal ((decodeShift s w).centreGrad^2)) ∧
    (∀ q ∈ D.cert.params, ∀ σ,
      (∫⁻ y, ENNReal.ofReal (‖fderiv ℝ (fun x => P.field q σ x - P.field 0 σ x) y‖^3)) ≤
        ENNReal.ofReal ((decodeShift s w).boxGrad^3)) := by
  obtain ⟨centreBound, boxBound⟩ := mesh_gradient_bounds s w (mesh_of_witness s w pass)
  exact ⟨fun σ => centreBound (fun x => P.field 0 σ x - D.given σ x) (centre σ),
    fun q hq σ => boxBound (fun x => P.field q σ x - P.field 0 σ x) (box q hq σ)⟩

end
end AlpogeBuckmaster.Translation.ShiftEnclosure
