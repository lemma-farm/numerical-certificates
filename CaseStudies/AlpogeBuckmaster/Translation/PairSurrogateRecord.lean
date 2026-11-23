import Translation.CellCalculusRecordPinsChecks
import Translation.PairSurrogatePinChecks

namespace AlpogeBuckmaster.Translation.PairSurrogate

open NumericalCertificates Breakdown.CertCell Breakdown.CellLayerSystem AssemblyGamma CellCalculusRecord
noncomputable section

variable {P : TensorTy} {s : RowShift.Layout n}

/-- The pairing input of the paper's cell hypothesis on the decoded record
with true closed-cell pin profiles. The cost and profile tests read the
same labels, charges and coefficients as this record. -/
theorem budget_on_record (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    {F : GivenShape.GivenShapeEntry k}
    (X : Instance.InstanceData k C nE nM) (N : CoerciveNumbers)
    (pin : Instance.IsPinInstance (l.withCharges w D same))
    (order : D.azimuthOrder ≠ 0)
    (cell : CellCalculus.CellCalculusConditions (l.withCharges w D same) (l.decode w D same))
    (act : ActuatorModes (l.withCharges w D same) F) (samp : Sampler (l.withCharges w D same))
    (B : ErrorTables (l.decodeWithPins w D same) errorDegree)
    (radius : Fin D.mesh.count → ℝ) (curvature : Fin D.mesh.count → Fin k → Label → ℝ)
    (slack : (l.pairSlack w).Checks)
    (check : Checks samp (l.profiles w (l.withCharges w D same) same) B X.actuatorModes radius curvature N.globalError) :
    ∃ ePair : Fin D.mesh.count → ℝ,
      InstancePair.IsPairSurrogate (l.withCharges w D same) (l.decodeWithPins w D same) X.actuatorModes ePair ∧
      (∑ K, (l.decodeWithPins w D same).kappaCost K) + ∑ K, ePair K ≤ N.globalError := by
  obtain ⟨pins, profiles⟩ := l.decodeWithPins_matches w D same
  obtain ⟨slack₁, slack₂, _⟩ := l.pairSlack_bounds w D same slack
  exact pairSurrogateBudget_of_checks act samp _ B _ radius curvature pin.mesh_valid
    (l.decodeWithPins_conditions w D same pin order cell) profiles (pins.pinExact pin) slack₁ slack₂ check

/-- Expand the finite pin coefficients for the bulk moments and check the
separate pointwise band comparison with the same physical pin decoder. -/
theorem gammaProfiles_on_record (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (pin : Instance.IsPinInstance (l.withCharges w D same)) (order : 0 < D.azimuthOrder)
    (bulk : PinBulkChecks (l.profiles w (l.withCharges w D same) same))
    (band : PinBandZeroChecks (l.profiles w (l.withCharges w D same) same)) :
    let A := l.profiles w (l.withCharges w D same) same
    let R := l.decodeWithPins w D same
    A.AEMatches R ∧ A.ExactBand R := by
  obtain ⟨pins, profiles⟩ := l.decodeWithPins_matches w D same
  exact ⟨pins.aeMatches profiles pin order bulk.sound, band.exactBand pins profiles⟩

end
end AlpogeBuckmaster.Translation.PairSurrogate
