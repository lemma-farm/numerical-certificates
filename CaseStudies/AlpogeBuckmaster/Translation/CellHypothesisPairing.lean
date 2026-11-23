import Translation.CellHypothesisContinuum
import Translation.CellCalculusRecordPrior
import Translation.PairSurrogateRecord

namespace AlpogeBuckmaster.Translation.CellHypothesis
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open CellCalculus CellCalculusRecord
noncomputable section

/-- Assemble all seventeen cell fields on the actual cell and tree records.
The credit matrices and surrogate-error budget are checked on this tree,
and the pin profile takes the actual values on closed cell boundaries. -/
theorem of_record_checks (l : FiniteLayout P layout k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (X : Instance.InstanceData k C nE nM) (N : CoerciveNumbers) (B : ReductionEntries k)
    (prior : ReductionAdjoint.Checks D X N B ∧ Instance.IsInstanceEntry D X ∧
      Bridge.IsModeClass D.cert.symmetries D.azimuthOrder)
    (order : D.azimuthOrder = layout.rows.azimuthOrder)
    (geometry : CellCalculusLayout.Geometry layout (l.toLayout.rowData w))
    (params : CellCalculusLayout.ParamReplay layout (l.toLayout.rowData w) (l.toLayout.plan w) w)
    (entries : EntryChecks l w D same) (charge : ResolvedCharges (l.withCharges w D same))
    (period : ∀ K, IsPeriodModel D.cert.params D.cert.period D.model.periodInverse (D.modelErrors K).periodInverse)
    (continuum : ContinuumConditionsGiven D X) (uniform : IsBoxUniform D)
    (bounds : ∃ b : GivenShape.BoundValuesEntry D, GivenShape.IsBoundValuesEntry D b)
    {F : GivenShape.GivenShapeEntry k} (act : PairSurrogate.ActuatorModes (l.withCharges w D same) F)
    (samp : PairSurrogate.Sampler (l.withCharges w D same))
    (errors : PairSurrogate.ErrorTables (l.decodeWithPins w D same) errorDegree)
    (radius : Fin D.mesh.count → ℝ) (curvature : Fin D.mesh.count → Fin k → ℤ × ℤ → ℝ)
    (slack : (l.pairSlack w).Checks)
    (pair : PairSurrogate.Checks samp (l.profiles w (l.withCharges w D same) same) errors
      X.actuatorModes radius curvature N.globalError)
    (s : TreeCandidate.Layout (l.decodeWithPins w D same)) (d : TreeCandidate.Tables s)
    (choose : Fin s.nodes → SignedTree.NodeChoice s.width s.columns)
    (tree : TreeCandidate.Checks s d choose) (credit : CreditChecks s d) :
    Breakdown.CertCell.CellHypothesis (l.withCharges w D same) X (l.decodeWithPins w D same)
      (TreeCandidate.decode s d) N.globalError := by
  obtain ⟨reduction, inst, mode, cell⟩ := l.conditions_with_prior w D same X N B prior
    order geometry params entries charge period
  obtain ⟨cont, box, bounded⟩ := continuum_on_record l w D X same continuum uniform bounds
  have az : D.azimuthOrder ≠ 0 := by rw [prior.1.base.azimuth]; decide
  have closed := l.decodeWithPins_conditions w D same inst.pins az cell
  have bp := PairSurrogate.budget_on_record l w D same X N inst.pins az cell
    act samp errors radius curvature slack pair
  exact of_tree_checks reduction inst mode closed s d choose tree credit bp
    (l.pairSlack_bounds w D same slack).2.2 cont bounded box

end
end AlpogeBuckmaster.Translation.CellHypothesis
