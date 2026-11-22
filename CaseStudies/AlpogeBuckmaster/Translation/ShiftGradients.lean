import Auxiliary.ShiftSamples
import Claims

namespace AlpogeBuckmaster.Translation.ShiftEnclosure
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem MeasureTheory
noncomputable section

attribute [local irreducible] Region.Mem certificate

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


/-- Transport the four analytic shift clauses to paper data once its fields have
been identified with the finite evaluations. A parameter seed is chosen once
per admissible parameter and works at every time and spatial point. -/
theorem shift_field_clauses (s : Layout) (w : Tensor (Data s))
    (D : CellLayerData s.chart.parameters C nE nM)
    (P : CellReduction.Instantiation.ProfileShapeEntry s.chart.parameters)
    (pass : ∀ x, (certificate s).premise.Mem w x → (certificate s).conclusion.Mem w x)
    (centre : ∀ σ, centreDifference s w (fun _ => 0) σ = fun x => P.field 0 σ x - D.given σ x)
    (box : ∀ q ∈ D.cert.params, ∃ z, ∀ σ,
      boxDifference s w z σ = fun x => P.field q σ x - P.field 0 σ x) :
    (∀ σ y, ‖P.field 0 σ y - D.given σ y‖ ≤ (decodeShift s w).centreSup) ∧
    (∀ q ∈ D.cert.params, ∀ σ y, ‖P.field q σ y - P.field 0 σ y‖ ≤ (decodeShift s w).boxSup) ∧
    (∀ σ, (∫⁻ y, ENNReal.ofReal (‖fderiv ℝ (fun x => P.field 0 σ x - D.given σ x) y‖^2)) ≤
      ENNReal.ofReal ((decodeShift s w).centreGrad^2)) ∧
    (∀ q ∈ D.cert.params, ∀ σ,
      (∫⁻ y, ENNReal.ofReal (‖fderiv ℝ (fun x => P.field q σ x - P.field 0 σ x) y‖^3)) ≤
        ENNReal.ofReal ((decodeShift s w).boxGrad^3)) := by
  refine ⟨?_, ?_, shift_gradient_clauses s w D P pass ?_ ?_⟩
  · intro σ y
    exact (congrFun (centre σ) y) ▸ (bounds_of_shift_witness s w pass _ σ).1 y
  · intro q hq σ y
    obtain ⟨z,hz⟩ := box q hq
    exact (congrFun (hz σ) y) ▸ (bounds_of_shift_witness s w pass z σ).2.1 y
  · intro σ
    exact (centre σ) ▸ (bounds_of_shift_witness s w pass _ σ).2.2.1
  · intro q hq σ
    obtain ⟨z,hz⟩ := box q hq
    exact (hz σ) ▸ (bounds_of_shift_witness s w pass z σ).2.2.2

end
end AlpogeBuckmaster.Translation.ShiftEnclosure
