import Translation.CellReductionInstalledFacts
import Translation.CellReductionNativeEnclosure
import Translation.InstanceDataReductionNativeInputs
import Translation.CellCalculusRecordPinsChecks

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates RealNode Breakdown Breakdown.CertCell CellCalculus Breakdown.CellLayerSystem
open Breakdown.CertCell.GivenShape FourierReference CellCalculusRecord
open InstanceData.Reduction (Layout parameters rowLayout)
open InstanceData.Reduction.Native (Sources InputLayout entries replayData cellMesh decodedData mesh_count
  instance_of_packed withCharges_eq)
noncomputable section

/-- Install the model-error views before attaching the shared reduction prefix. -/
def installedCellSources (s : Layout n width c e m) (extra : ℕ) (l : Record s extra)
    (src : Sources s (Data s extra)) : Sources s (Data s extra) :=
  {src with cells := installedCosts s extra l}

/-- The cell record and the original reduction both read the projections
used by the installed coefficients and model-error checks. -/
def nativeInstalledSources (s : Layout n width c e m) (extra : ℕ) (l : Record s extra)
    (src : Sources s (Data s extra)) : Sources s (Data s extra) :=
  nativeSources s extra (installedCellSources s extra l src)

/-- Assemble the cell conditions on the unclosed record used by the pair
budget replay. -/
theorem InstalledFacts.conditions {rows : RowShift.Layout n} {l : FiniteLayout P rows k}
    {w : Tensor P} {D : CellLayerData k C e m} {same : l.toLayout.mesh w = D.mesh}
    (facts : InstalledFacts l w D same) :
    CellCalculusConditions (l.withCharges w D same) (l.decode w D same) :=
  l.conditions_of_resolved_checks w D same
    facts.order facts.geometry facts.params facts.entries facts.charge facts.period

/-- The six checked inputs yield the eleven cell conditions with the exact
pin coefficients on the closed cells. -/
theorem InstalledFacts.closedPinConditions {rows : RowShift.Layout n} {l : FiniteLayout P rows k}
    {w : Tensor P} {D : CellLayerData k C e m} {same : l.toLayout.mesh w = D.mesh}
    (facts : InstalledFacts l w D same) (pin : Instance.IsPinInstance (l.withCharges w D same))
    (azimuth : D.azimuthOrder ≠ 0) :
    CellCalculusConditions (l.withCharges w D same) (l.decodeWithPins w D same) :=
  l.decodeWithPins_conditions w D same pin azimuth facts.conditions

variable {n width c e m extra : ℕ} {s : Layout n width c e m} {l : Record s extra}
local notation "P" => Data s extra
local notation "S" => RowActuators.Layout.rowShift (rowLayout s)
variable {rows : ResolvedCoefficientRows (Data s extra) (rowLayout s).rowShift}
variable {basis : BasisFields (Data s extra) n}
variable {pivots : ParameterSlices (installedRecord s extra l).toLayout}

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1600000 in
/-- The same complete cell witness supplies the original instance and six
installed facts. The lower coefficient proof uses the very rows tested by
the resolved leaves. The result is on the paper records of the native input. -/
def cellCalculus_from_complete
    (src : Sources s P) (v : InputLayout s (nativeInstalledSources s extra l src))
    (w : (completeCellCertificate l rows basis pivots).witness)
    (degrees : CellCalculusLayout.positiveDegrees S)
    (linked : ∀ K ι, ((pivots.values K ι).eval (.cons w.val .nil)).get .here =
      CellParam.Selection.blockTensor (((installedRecord s extra l).toLayout.plan w.val).selection K ι))
    {cover : ModeCoverLabels.Layout e m}
    (A : let a := nativeInstalledSources s extra l src
         let b := entries s a v.shells v.offset w.val
         CoefficientEnclosure.CoverData (replayData s a w.val v.reps b) cover)
    (cls : cover.Bucket → Fin c)
    (lower : let a := nativeInstalledSources s extra l src
      let b := entries s a v.shells v.offset w.val
      let d := replayData s a w.val v.reps b
      let same := cellMesh s a w.val v.reps b
      CoefficientConditions d ((coverWithResolvedRows (installedRecord s extra l) rows w.val d same A).decode cls))
    (valid : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (u : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs u.val)
    (regular : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (u : (ProfileField.certificate c rs).witness),
      DifferentiableKeys (ProfileField.shapeParams c rs u.val) (ProfileField.givenJets c rs u.val).model)
    (fourier : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (u : (ProfileField.certificate c rs).witness),
      let A := ProfileField.shapeParams c rs u.val
      let F := (ProfileField.givenJets c rs u.val).model
      ConjugateKeys A F ∧ FlipKeys A F ∧ ExactModes A F ∧ HessianWaves A F) :
    let a := nativeInstalledSources s extra l src
    let b := entries s a v.shells v.offset w.val
    let d := replayData s a w.val v.reps b
    let same := cellMesh s a w.val v.reps b
    let I := v.inputs s a w.val
    PProd (InstalledFacts (installedRecord s extra l) w.val d same) (CellCalculusConditions I.D I.R) := by
  intro a b d same I
  let L := installedRecord s extra l
  let seed := decodedData s a w.val v.reps b.offset
  let count := mesh_count s a w.val v.reps b.offset
  have facts : InstalledFacts L w.val d same :=
    installedFacts_of_witness (s := s) (extra := extra) w v.reps seed count b degrees linked A cls lower agree regular fourier
  let cells := installedPrograms (s := s) (extra := extra) l rows basis
  let original := originalWitness (s := s) (extra := extra) (cells := cells) pivots
    (installedWitness (s := s) (extra := extra) (l := l) (rows := rows) (basis := basis) (pivots := pivots) w)
  let r := reductionWitness (s := s) (extra := extra) (cells := cells) original
  have rValue : r.val = a.data w.val := reductionWitness_val (s := s) (extra := extra) (cells := cells) original
  have reductionPass : IncludedAt (a.data w.val) (InstanceData.Reduction.certificate s).premise
      (InstanceData.Reduction.certificate s).conclusion := rValue ▸ r.property
  have inst : Instance.IsInstanceEntry d (InstanceData.Reduction.instanceData s (a.data w.val)) :=
    (instance_of_packed valid agree s a v.shells v.offset w.val v.reps v.globalError reductionPass).2.1
  have fixed : L.withCharges w.val d same = d := withCharges_eq s a w.val v.reps b
  have pin : Instance.IsPinInstance (L.withCharges w.val d same) := fixed.symm ▸ inst.pins
  refine ⟨facts, ?_⟩
  dsimp only [I, InputLayout.inputs]
  exact facts.closedPinConditions pin (ne_of_gt inst.actuators.azimuth_pos)

end
end AlpogeBuckmaster.Translation.CellReduction
