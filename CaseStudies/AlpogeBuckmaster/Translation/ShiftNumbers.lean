import Translation.ShiftDomain
import Auxiliary.ShiftCharges
import Auxiliary.ShiftFields

namespace AlpogeBuckmaster.Translation.ShiftEnclosure
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
noncomputable section

attribute [local irreducible] Region.Mem certificate differences familyField referenceField

/-- Install the parameter domain, the three scalar inputs to the shift sums,
and the profile and reference functions evaluated from finite coefficients. -/
def withShiftData (s : Layout) (w : Tensor (Data s)) (D : CellLayerData s.chart.parameters C nE nM) :
    CellLayerData s.chart.parameters C nE nM :=
  let d := withParameters s w D.cert
  {D with cert := {d with weight := packedEntry w 0 ScalarField.weight.column
                          gapSize := packedEntry w 0 ScalarField.gapSize.column
                          formShift := packedEntry w 0 ScalarField.formShift.column
                          profile := familyAt s w}
          given := referenceAt s w}

private theorem box_eq (s : Layout) (w : Tensor (Data s)) (q : Fin s.chart.parameters → ℝ) (σ : ℝ) :
    boxAt s w q σ = fun y => familyAt s w q σ y - familyAt s w 0 σ y := by
  funext y
  ext i
  change ((differencesAt s w q σ y).get (.next .here)) (vecCoord i) = _
  exact (differences_entries s w q σ y i).2

/-- The remaining identification concerns the authors' shape-entry evaluator.
All ten shift clauses, including both gradient integrals and both scalar sums,
then follow from the same witness. -/
theorem shiftNumbersBounded_of_profile (s : Layout) (w : (certificate s).witness)
    (D : CellLayerData s.chart.parameters C nE nM)
    (P : CellReduction.Instantiation.ProfileShapeEntry s.chart.parameters)
    (profile : ∀ q ∈ (withShiftData s w.val D).cert.params, P.field q = familyAt s w.val q) :
    ShiftNumbersBounded (withShiftData s w.val D) P (decodeShift s w.val) := by
  let v := fun (f : ScalarField) => packedEntry w.val 0 f.column
  have sign (f : ScalarField) (h : f ∈ nonnegativeFields) : 0 ≤ v f := by
    rw [show v f = scalarValue (scalarData s w.val) f from (scalarData_value s w.val f).symm]
    exact nonnegative_of_scalar_witness (scalarWitness s w) f h
  have hz : 0 ∈ (withShiftData s w.val D).cert.params := by
    constructor
    · intro j hj
      change |(0 : ℝ)| ≤ packedEntry w.val (offRadius s) j.val
      rw [abs_zero]
      exact (parameter_signs s w).1 j hj
    · change (∑ j ∈ (adjoints s)ᶜ, (packedEntry w.val (offScale s) j.val * (0 : ℝ))^2) ≤ (v .stiffRadius)^2
      simp
      exact sq_nonneg _
  have hc (σ) : centreDifference s w.val (fun _ => 0) σ =
      fun y => P.field 0 σ y - (withShiftData s w.val D).given σ y := by
    rw [centre_eq,profile 0 hz]
    rfl
  have hb (q) (hq : q ∈ (withShiftData s w.val D).cert.params) :
      ∃ z, ∀ σ, boxDifference s w.val z σ = fun y => P.field q σ y - P.field 0 σ y := by
    obtain ⟨z,he⟩ := box_seed s w q hq
    exact ⟨z,fun σ => by rw [he σ,box_eq,profile q hq,profile 0 hz]⟩
  obtain ⟨cs,bs,cg,bg⟩ := shift_field_clauses s w.val (withShiftData s w.val D) P w.property hc hb
  exact ⟨sign .centreSup (by decide),sign .centreGrad (by decide),sign .boxSup (by decide),
    sign .boxGrad (by decide),cs,bs,cg,bg,shift_charge_bound s w false,shift_charge_bound s w true⟩

end
end AlpogeBuckmaster.Translation.ShiftEnclosure
