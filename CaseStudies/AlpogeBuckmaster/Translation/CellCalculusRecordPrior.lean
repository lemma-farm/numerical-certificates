import Translation.CellCalculusRecordReductionPreserve
import Translation.CellCalculusRecordChecks

namespace AlpogeBuckmaster.Translation.CellCalculusRecord
open NumericalCertificates Breakdown Breakdown.CertCell CellCalculus Breakdown.CellLayerSystem
noncomputable section

variable {P : TensorTy} {s : RowShift.Layout n} {k : ℕ}

/-- The earlier reduction and instance predicates, and all eleven cell
calculus clauses, use the same charged layer and its decoded entry. -/
theorem FiniteLayout.conditions_with_prior (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (X : Instance.InstanceData k C nE nM) (N : CoerciveNumbers) (B : ReductionEntries k)
    (prior : ReductionAdjoint.Checks D X N B ∧ Instance.IsInstanceEntry D X ∧
      Bridge.IsModeClass D.cert.symmetries D.azimuthOrder)
    (order : D.azimuthOrder = s.rows.azimuthOrder)
    (geometry : CellCalculusLayout.Geometry s (l.toLayout.rowData w))
    (params : CellCalculusLayout.ParamReplay s (l.toLayout.rowData w) (l.toLayout.plan w) w)
    (checks : EntryChecks l w D same) (charge : ResolvedCharges (l.withCharges w D same))
    (period : ∀ K, IsPeriodModel D.cert.params D.cert.period D.model.periodInverse
      (D.modelErrors K).periodInverse) :
    let Q := l.withCharges w D same
    ReductionAdjoint.Checks Q X N B ∧ Instance.IsInstanceEntry Q X ∧
      Bridge.IsModeClass Q.cert.symmetries Q.azimuthOrder ∧
      CellCalculusConditions Q (l.decode w D same) := by
  intro Q
  obtain ⟨reduction,instanceEntry,mode⟩ := l.prior_of_charges w D same prior.1 prior.2.1 prior.2.2
  exact ⟨reduction,instanceEntry,mode,
    l.conditions_of_resolved_checks w D same order geometry params checks charge period⟩

end
end AlpogeBuckmaster.Translation.CellCalculusRecord
