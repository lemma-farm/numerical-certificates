import Translation.CellHypothesis
import Translation.CellCalculusRecord

namespace AlpogeBuckmaster.Translation.CellHypothesis
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open CellCalculusRecord
noncomputable section

private theorem uniform_of_charges (D : CellLayerData k C nE nM)
    (ch : Option (Fin D.mesh.count) → ModeCharges) (h : IsBoxUniform D) :
    IsBoxUniform {D with charges := ch} :=
  ⟨h.model_eq, h.classOf_eq, h.convD_eq, h.convZ_eq, h.eps_eq, h.mu_eq, h.c_eq, h.cμ_eq, h.bounds_eq⟩

private theorem bounds_of_charges (D : CellLayerData k C nE nM)
    (ch : Option (Fin D.mesh.count) → ModeCharges)
    (h : ∃ B : GivenShape.BoundValuesEntry D, GivenShape.IsBoundValuesEntry D B) :
    ∃ B : GivenShape.BoundValuesEntry {D with charges := ch}, GivenShape.IsBoundValuesEntry _ B := by
  obtain ⟨b,hb⟩ := h
  exact ⟨⟨b.valueSets,b.speedChart,b.epsSpeed,b.muSpeed⟩,hb.bounds_eq,hb.eps_speed_eq,hb.mu_speed_eq⟩

private theorem continuum_of_charges (D : CellLayerData k C nE nM)
    (X : Instance.InstanceData k C nE nM) (ch : Option (Fin D.mesh.count) → ModeCharges)
    (h : ContinuumConditionsGiven D X) : ContinuumConditionsGiven {D with charges := ch} X := by
  obtain ⟨E,he⟩ := h.coefficients
  exact ⟨h.enclosure_admissible, h.values_flip,
    ⟨E,he.valid,he.covers,he.floor_bound,he.resolved_valid,he.resolved_floor⟩⟩

/-- The enclosure, coefficient, and box facts from the original reduction are
retained by the layer used for the finite cell calculus. -/
theorem continuum_on_record (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (X : Instance.InstanceData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (continuum : ContinuumConditionsGiven D X) (uniform : IsBoxUniform D)
    (bounds : ∃ B : GivenShape.BoundValuesEntry D, GivenShape.IsBoundValuesEntry D B) :
    let Q := l.withCharges w D same
    ContinuumConditionsGiven Q X ∧ IsBoxUniform Q ∧
      ∃ b : GivenShape.BoundValuesEntry Q, GivenShape.IsBoundValuesEntry Q b := by
  let ch := (l.withCharges w D same).charges
  exact ⟨continuum_of_charges D X ch continuum, uniform_of_charges D ch uniform, bounds_of_charges D ch bounds⟩

end
end AlpogeBuckmaster.Translation.CellHypothesis
