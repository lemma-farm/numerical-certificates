import Translation.AssemblyRowFunctionalNativeActuators
import Translation.AssemblyRowFunctionalNativeBudget
import Translation.AssemblyRowFunctionalNativeGroups
import Translation.AssemblyRowFunctionalNativeTestShape

namespace AlpogeBuckmaster.Translation.AssemblyRows
open NumericalCertificates Breakdown.CertCell CellCalculus Assembly GivenShape
open PairSurrogate (ActuatorModes Sampler)
noncomputable section

variable {D : CellLayerData k C e m} {R : CellCalculusEntry D}

/-- Numerical row-functional inputs are the checked budgets, polynomial shape
residuals, actuator envelopes and harmonic sums on the installed data. -/
structure NativeRowFunctionChecks (A : AssemblyEntry D R) (Q : CouplingEntries D R)
    (sampler : Sampler D) (envelopes : RowEnvelopeViews A degree P) (w : Tensor P) : Prop where
  budget : NativeRowBudgetChecks A Q
  shape : TestShapeChecks A
  actuators : RowActuatorChecks A sampler envelopes w
  groups : GroupAmplitudeChecks Q

theorem NativeRowFunctionChecks.inputs {A : AssemblyEntry D R} {Q : CouplingEntries D R}
    {sampler : Sampler D} {envelopes : RowEnvelopeViews A degree P} {w : Tensor P}
    (h : NativeRowFunctionChecks A Q sampler envelopes w)
    (inst : Instance.IsRowInstance D τ) (rows : RowConditions D R A)
    (cell : CellCalculusConditions D R) {F : GivenShapeEntry k} (act : ActuatorModes D F)
    (closed : ∀ i, (D.actuatorValues i).IsConjugateClosed D.mesh.box)
    (installed : ∀ K, (A.blocks K).actuatorModel = cellActuatorModel D K) :
    RowFunctionalInputs A Q := by
  have mesh := inst.values.mesh_valid
  have model := actuatorQuadratureMatches_of_cellModel mesh inst.values.azimuth_pos.ne' closed installed
  exact {
    cell_conditions := cell
    budgets := h.budget.sound.1
    coverage := h.budget.sound.2
    tests_valid := tests_valid_of_shape inst rows cell h.shape
    actuator_err := h.actuators.error act mesh model
    actuator_model_regular := actuator_model_regular_of_matches model
      (fun K l hl => by rw [installed K]; exact cellActuatorModel_outside D K l hl)
    actuator_off_rows := h.actuators.off_rows model
    group_velocity := h.groups.velocity mesh
    group_curl := h.groups.curl mesh
    period_box := fun q hq K => cell.period_model K q hq }

end
end AlpogeBuckmaster.Translation.AssemblyRows
