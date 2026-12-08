import UpstreamCellFourier
import UpstreamNativeContinuumCheck
import Translation.CellReductionNativeInstalledCover

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates RealNode Breakdown Breakdown.CertCell CellCalculus
open Breakdown.CertCell.GivenShape FourierReference CellCalculusRecord
open ModeCoverNative (ChecksLayout)
open InstanceData.Reduction (Layout parameters rowLayout)
open InstanceData.Reduction.Native (Sources InputLayout entries replayData cellMesh)
noncomputable section

variable {s : Layout n width c e m} {extra : ℕ}

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1700000 in
/-- All eleven closed-pin cell conditions and the continuum facts follow
on the actual native inputs of the one installed certificate. -/
def installedNativeCell_of_witness
    (l : Record s extra) (basis : BasisFields (Data s extra) n)
    (b : NativePivotBases (Data s extra) (rowLayout s).rowShift) (inverse : NativeInverses l)
    (src : Sources s (Data s extra)) (v : InputLayout s (nativeInstalledSources s extra l src))
    (secants : SecantTable s.weights.bounds.labels) {cover : ModeCoverLabels.Layout e m}
    (L : ChecksLayout s (nativeInstalledSources s extra l src) cover tableWidth)
    (w : (installedCellCover l basis b inverse src v secants L).witness) :
    let source := nativeInstalledSources s extra l src
    let B := entries s source v.shells v.offset w.val
    let d := replayData s source w.val v.reps B
    let same := cellMesh s source w.val v.reps B
    let I := v.inputs s source w.val
    PProd (InstalledFacts (installedRecord s extra l) w.val d same)
      (CellCalculusConditions I.D I.R ∧ ContinuumConditionsGiven I.D I.X ∧ IsBoxUniform I.D ∧
        ∃ F : BoundValuesEntry I.D, IsBoundValuesEntry I.D F) := by
  intro source B d same I
  let rows := coverRows (S := (rowLayout s).rowShift) L.table L.tableData
  let program := installedPrograms (s := s) (extra := extra) l rows basis
  let raw := installedCellSources s extra l src
  let wc := continuumFromInstalledCover (s := s) (extra := extra) l basis b inverse src v secants L w
  have cont := native_continuum_of_witness s extra program v.reps secants raw cover L
    v.shells v.offset v.globalError wc
  have h := cellCalculus_from_installed_cover (s := s) (extra := extra) l basis b inverse src v secants L w cont.2
    ProfileField.givenJets_model_valid ProfileField.agreesWithPaper_of_witness
    witness_differentiableKeys witness_cellFourier
  have physical : ContinuumConditionsGiven I.D I.X ∧ IsBoxUniform I.D ∧
      ∃ F : BoundValuesEntry I.D, IsBoundValuesEntry I.D F := by
    dsimp only [I]
    rw [v.layer_eq s source w.val]
    exact cont.1
  exact ⟨h.1,h.2,physical⟩

/-- info: 'AlpogeBuckmaster.Translation.CellReduction.installedNativeCell_of_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms installedNativeCell_of_witness

end
end AlpogeBuckmaster.Translation.CellReduction
