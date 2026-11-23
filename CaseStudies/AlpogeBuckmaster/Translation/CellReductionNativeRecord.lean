import Translation.CellReductionNativeCharges
import Translation.CellReductionNativeActuators
import Translation.CellCalculusRecordPinsChecks
import Translation.CellCalculusRecordChecks
import Translation.CellReductionRegularity
import Translation.EnclosureChecks

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates Breakdown Breakdown.CertCell CellCalculus Breakdown.CellLayerSystem
open WeightEnclosure.Cumulative (EnclosureChecks)
noncomputable section

private theorem conditions_on_layer {A D : CellLayerData k C e m} (eq : A = D)
    (R : CellCalculusEntry A) (h : CellCalculusConditions A R) :
    CellCalculusConditions D (cast (congrArg CellCalculusEntry eq) R) := by
  cases eq
  exact h

private theorem checked_on_layer {rows : RowShift.Layout n} (l : CellCalculusRecord.FiniteLayout P rows k)
    (w : Tensor P) (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (installed : l.withCharges w D same = D) (pin : Instance.IsPinInstance D)
    (nonzero : D.azimuthOrder ≠ 0) (order : D.azimuthOrder = rows.rows.azimuthOrder)
    (geometry : CellCalculusLayout.Geometry rows (l.toLayout.rowData w))
    (params : CellCalculusLayout.ParamReplay rows (l.toLayout.rowData w) (l.toLayout.plan w) w)
    (entries : CellCalculusRecord.EntryChecks l w D same) (charges : CellCalculusRecord.ResolvedCharges D)
    (period : ∀ K, IsPeriodModel D.cert.params D.cert.period D.model.periodInverse
      (D.modelErrors K).periodInverse) :
    CellCalculusConditions D (cast (congrArg CellCalculusEntry installed) (l.decodeWithPins w D same)) := by
  have charChecks : CellCalculusRecord.ResolvedCharges (l.withCharges w D same) := installed.symm ▸ charges
  have pinInstance : Instance.IsPinInstance (l.withCharges w D same) := installed.symm ▸ pin
  have cellConditions := l.conditions_of_resolved_checks w D same order geometry params entries charChecks period
  exact conditions_on_layer installed _ (l.decodeWithPins_conditions w D same pinInstance nonzero cellConditions)

/-- Use the closed-boundary pin coefficients on the native layer carrying the
same interior and exterior charges. -/
def closedPinRecord (s : Reduction.Layout n width c e m) (a : Sources s P) (w : Tensor P)
    (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (parameters s)) :
    CellCalculusEntry (replayData s a w reps B) :=
  cast (congrArg CellCalculusEntry (withCharges_eq s a w reps B))
    ((a.cells.forReduction s a.reduction).decodeWithPins w (replayData s a w reps B) (cellMesh s a w reps B))

set_option maxHeartbeats 1000000 in
/-- Preserve the cumulative enclosure and reduction facts and prove the
cell conditions and actuator closure on the same native layer. -/
theorem closedPinRecord_checks (s : Reduction.Layout n width c e m) (a : Sources s P) (w : Tensor P)
    (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (parameters s)) (N : CoerciveNumbers)
    (prior : EnclosureChecks (replayData s a w reps B) (instanceData s (a.data w)) N B)
    (order : (replayData s a w reps B).azimuthOrder = (rowLayout s).rowShift.rows.azimuthOrder)
    (geometry : CellCalculusLayout.Geometry (rowLayout s).rowShift
      ((a.cells.forReduction s a.reduction).toLayout.rowData w))
    (params : CellCalculusLayout.ParamReplay (rowLayout s).rowShift
      ((a.cells.forReduction s a.reduction).toLayout.rowData w)
      ((a.cells.forReduction s a.reduction).toLayout.plan w) w)
    (entries : CellCalculusRecord.EntryChecks (a.cells.forReduction s a.reduction) w
      (replayData s a w reps B) (cellMesh s a w reps B))
    (charges : CellCalculusRecord.ResolvedCharges (replayData s a w reps B))
    (period : let d := replayData s a w reps B
      ∀ K, IsPeriodModel d.cert.params d.cert.period d.model.periodInverse (d.modelErrors K).periodInverse) :
    let d := replayData s a w reps B
    EnclosureChecks d (instanceData s (a.data w)) N B ∧
      CellCalculusConditions d (closedPinRecord s a w reps B) ∧
      ∀ i, (d.actuatorValues i).IsConjugateClosed d.mesh.box := by
  intro d
  let l := a.cells.forReduction s a.reduction
  let same := cellMesh s a w reps B
  have installed : l.withCharges w d same = d := withCharges_eq s a w reps B
  have azimuth : d.azimuthOrder = 19 := prior.reduction.base.azimuth
  have nonzero : d.azimuthOrder ≠ 0 := by rw [azimuth]; decide
  exact ⟨prior, checked_on_layer l w d same installed prior.instance_entry.pins nonzero order
    geometry params entries charges period, actuators_closed s a w reps B⟩

private theorem charges_on_layer {A D : CellLayerData k C e m} (eq : A = D)
    (R : CellCalculusEntry A) (h : Assembly.EntryChargesRegular A R) :
    Assembly.EntryChargesRegular D (cast (congrArg CellCalculusEntry eq) R) := by
  cases eq
  exact h

/-- The finite corner checks supply assembly charge regularity for the
native closed-pin record. -/
theorem closedPinRecord_chargeRegular (s : Reduction.Layout n width c e m) (a : Sources s P)
    (w : Tensor P) (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (parameters s))
    (mesh : IsCellMesh (replayData s a w reps B).mesh)
    (checks : let l := a.cells.forReduction s a.reduction
      (l.charges w).Checks (l.toLayout.mesh w).resolved) :
    Assembly.EntryChargesRegular (replayData s a w reps B) (closedPinRecord s a w reps B) :=
  charges_on_layer (withCharges_eq s a w reps B) _
    ((a.cells.forReduction s a.reduction).entry_regularity w (replayData s a w reps B)
      (cellMesh s a w reps B) mesh checks).1

private def tree_on_layer {A D : CellLayerData k C e m} (eq : A = D)
    {R : CellCalculusEntry A} (T : TreeEntry A R) : TreeEntry D (cast (congrArg CellCalculusEntry eq) R) := by
  cases eq
  exact T

/-- Reindex the same signed tree by the native layer and its closed-pin record. -/
def closedPinTree (s : Reduction.Layout n width c e m) (a : Sources s P) (w : Tensor P)
    (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (parameters s))
    (T : let d := replayData s a w reps B
      let l := a.cells.forReduction s a.reduction
      let same := cellMesh s a w reps B
      TreeEntry (l.withCharges w d same) (l.decodeWithPins w d same)) :
    TreeEntry (replayData s a w reps B) (closedPinRecord s a w reps B) :=
  tree_on_layer (withCharges_eq s a w reps B) T

private theorem hypothesis_on_layer {A D : CellLayerData k C e m} (eq : A = D)
    (X : Instance.InstanceData k C e m) {R : CellCalculusEntry A} {T : TreeEntry A R} {err : ℝ}
    (h : Breakdown.CertCell.CellHypothesis A X R T err) :
    Breakdown.CertCell.CellHypothesis D X (cast (congrArg CellCalculusEntry eq) R) (tree_on_layer eq T) err := by
  cases eq
  exact h

/-- An established cell hypothesis for the closed-pin decoder is the same
outer hypothesis on the native layer and its reindexed tree. -/
theorem cellHypothesis_on_native (s : Reduction.Layout n width c e m) (a : Sources s P) (w : Tensor P)
    (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (parameters s)) (err : ℝ)
    (T : let d := replayData s a w reps B
      let l := a.cells.forReduction s a.reduction
      let same := cellMesh s a w reps B
      TreeEntry (l.withCharges w d same) (l.decodeWithPins w d same))
    (h : let d := replayData s a w reps B
      let l := a.cells.forReduction s a.reduction
      let same := cellMesh s a w reps B
      Breakdown.CertCell.CellHypothesis (l.withCharges w d same) (instanceData s (a.data w))
        (l.decodeWithPins w d same) T err) :
    Breakdown.CertCell.CellHypothesis (replayData s a w reps B) (instanceData s (a.data w))
      (closedPinRecord s a w reps B) (closedPinTree s a w reps B T) err :=
  hypothesis_on_layer (withCharges_eq s a w reps B) _ h

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
