import Translation.CellReductionNativeInstalled
import Translation.CellReductionInstalledOffsetPivot
import Translation.CellReductionCoverRows
import Translation.CellReductionNativeContinuum

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates RealNode Breakdown Breakdown.CertCell CellCalculus Breakdown.CellLayerSystem
open Breakdown.CertCell.GivenShape FourierReference CellCalculusRecord
open InstanceData.Reduction (Layout parameters rowLayout)
open InstanceData.Reduction.Native (Sources InputLayout entries replayData cellMesh)
open ModeCoverNative (ChecksLayout)
noncomputable section

set_option maxRecDepth 2400
set_option maxHeartbeats 1000000

variable {s : Layout n width c e m} {extra : ℕ}
local notation "P" => Data s extra
local notation "rowConfig" => RowActuators.Layout.rowShift (rowLayout s)

variable (l : Record s extra) (basis : BasisFields (Data s extra) n)
  (b : NativePivotBases (Data s extra) (rowLayout s).rowShift) (inverse : NativeInverses l)
  (src : Sources s (Data s extra)) (v : InputLayout s (nativeInstalledSources s extra l src))
  (secants : SecantTable s.weights.bounds.labels) {cover : ModeCoverLabels.Layout e m}
  (L : ChecksLayout s (nativeInstalledSources s extra l src) cover tableWidth)

local notation "source" => nativeInstalledSources s extra l src
local notation "coeffRows" => coverRows (S := rowConfig) (ChecksLayout.table L) (ChecksLayout.tableData L)
local notation "pivots" => installedNativePivots l b inverse
local notation "base" => installedOffsetPivots (s := s) (extra := extra) l coeffRows basis b inverse (InputLayout.reps v) secants source
  (InputLayout.shells v) (InputLayout.offset v)
local notation "program" => installedPrograms (s := s) (extra := extra) l coeffRows basis

/-- Every installed leaf reads the coefficient table tested by the cover.
The cover, native pivot bases and original installed prefix share one tensor. -/
def installedCellCover :=
  join (identityView P) (identityView P) base (L.coverCertificate v.reps)

variable (w : (installedCellCover l basis b inverse src v secants L).witness)

def pivotsFromCover : (base).witness :=
  firstWitness (identityView P) (identityView P) base (L.coverCertificate v.reps) w

attribute [local irreducible] join withEnclosure withOffset installedPrograms

/-- Restore the continuum view by projecting the original enclosure branch
and the cover tests. Both projections retain the complete parent tensor. -/
def continuumFromInstalledCover :
    (withContinuum s extra program v.reps secants (src := installedCellSources s extra l src) L).witness := by
  let enc := withEnclosure s extra program v.reps secants
  let covers := L.coverCertificate v.reps
  let idView := identityView P
  change (join idView idView enc covers).witness
  let wp := pivotsFromCover l basis b inverse src v secants L w
  let wi := offsetFromPivots l coeffRows basis b inverse v.reps secants source v.shells v.offset wp
  let wo := offsetFromInstalled (s := s) (extra := extra) l coeffRows basis pivots v.reps secants source v.shells v.offset wi
  let we := enclosureOfOffset s extra program v.reps secants source v.shells v.offset wo
  let wc := lastWitness (identityView P) (identityView P) base (L.coverCertificate v.reps) w
  have pass := (join_included_iff idView idView enc covers w.val).2 ⟨we.property,wc.property⟩
  exact ⟨w.val,pass⟩

theorem continuumFromInstalledCover_val :
    (continuumFromInstalledCover l basis b inverse src v secants L w).val = w.val := rfl

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1600000 in
/-- The closed-pin cell conditions use all the installed checks together with
the lower coefficient theorem for this exact finite cover. -/
def cellCalculus_from_installed_cover
    (lower : let B := entries s source v.shells v.offset w.val
      CoefficientConditions (replayData s source w.val v.reps B) (L.nativeCoefficientEntry v.reps w.val B))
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
    let B := entries s source v.shells v.offset w.val
    let d := replayData s source w.val v.reps B
    let same := cellMesh s source w.val v.reps B
    let I := v.inputs s source w.val
    PProd (InstalledFacts (installedRecord s extra l) w.val d same) (CellCalculusConditions I.D I.R) := by
  intro B d same I
  let wp := pivotsFromCover l basis b inverse src v secants L w
  let wc := completeFromPivots l coeffRows basis b inverse v.reps secants source v.shells v.offset wp
  let cls := WeightEnclosure.LabelAlignment.classes s.weights.weights cover
  let chart := (WeightEnclosure.decodeWeights s.weights.weights
    (InstanceData.Reduction.weightData s (Sources.data source w.val))).chart
  let A := (L.table.reindex (congrArg CellMesh.count same).symm).decode (D := d)
    (project L.tableData w.val) chart
  have unchanged : coverWithResolvedRows (s := rowConfig) (installedRecord s extra l) coeffRows
      w.val d same (layout := cover) A = A :=
    coverWithResolvedRows_from_table_eq (installedRecord s extra l) L.table L.tableData w.val d same chart
  have lowerHere : CoefficientConditions d (A.decode cls) := lower
  have hf : CoefficientConditions d ((coverWithResolvedRows (installedRecord s extra l)
      coeffRows w.val d same A).decode cls) := unchanged.symm ▸ lowerHere
  exact cellCalculus_from_complete (s := s) (extra := extra) src v wc
    (degreesFromPivots l coeffRows basis b inverse v.reps secants source v.shells v.offset wp)
    (linkedFromPivots l coeffRows basis b inverse v.reps secants source v.shells v.offset wp)
    A cls hf valid agree regular fourier

end
end AlpogeBuckmaster.Translation.CellReduction
