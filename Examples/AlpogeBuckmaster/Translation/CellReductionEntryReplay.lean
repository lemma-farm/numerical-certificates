import Translation.CellReductionEntryInstalled
import Translation.CellReductionEntryBasis
import Translation.CellReductionEntryRange
import Translation.AssemblyGammaNativeInstalled
import Translation.AssemblyEntryChecksNativeStaticReplay
import Translation.AssemblyEntryChecksNativeRemainderSource
import Translation.AssemblyEntryChecksNativeShapeInstalled
import Translation.AssemblyRowFunctionalNativeBandStatic
import Translation.InstanceDataReductionNativeCompanions
import Translation.InstanceDataReductionNativeEntryConditions
import Translation.AssemblyRowFunctionalNativeQuadratureReplay
import Translation.CellReductionEntryPivotBasis
import Translation.CellReductionEntryRows
import Translation.CellReductionEntryElimination

namespace AlpogeBuckmaster.Translation.CellReduction.CellLayout

open NumericalCertificates Breakdown.CertCell CellCalculus Assembly AssemblyRows
open TreeCandidate.Program (read)
open InstanceData.Reduction (Layout rowLayout)
open InstanceData.Reduction.Native
open WeightEnclosure.Cumulative (withSecantCertificate sharedPrograms)
open AssemblyEntryChecksNative (nativeRowShiftWitness nativeRowWitness_matches)
noncomputable section
set_option maxRecDepth 3000
set_option maxHeartbeats 1500000
set_option hygiene false

variable {n width c e m extra envelopeDegree : ℕ}
variable {s : Layout n width c e m} {record : Record s extra}
    {sources : Sources s (Data s extra)} (z : CellLayout s extra record sources)
variable (l : EntryLayout s z.source z.input envelopeDegree)
    (companions : SharedRows (Data s extra))

local notation "a" => z.source
local notation "v" => z.input
local notation "p" => z.entryPrograms l companions

variable (w : (p).certificate.witness)

local notation "I" => (v).inputs s a w.val
local notation "data₀" => replayData s a w.val (v).reps (entries s a (v).shells (v).offset w.val)
local notation "meshEq₀" => cellMesh s a w.val (v).reps (entries s a (v).shells (v).offset w.val)
local notation "layout₀" => (a).cells.forReduction s (a).reduction
local notation "layer₀" => (layout₀).withCharges w.val data₀ meshEq₀
local notation "rec₀" => (layout₀).decodeWithPins w.val data₀ meshEq₀
local notation "rows" => (p).rowsPass w
local notation "baseRow" => l.baseRowPass z.radial z.height z.pivotBasis rows
local notation "reduction" => reductionPass_of_chargeWitness s a (z.entryChargePass l companions w)

theorem entryRangeMatches :
    ((v).nativeRange s a w.val l.query).Matches w.val :=
  l.nativeRangeMatches baseRow

/-- The entry row certificate and direction comparisons read the checked
dictionary and range addresses of the signed tree. -/
theorem installedEntryChecks :
    let L := (v).rowAxes s a w.val
    let W := (v).rowBlockTables s a w.val
    let S := (v).rowSeeds s a w.val ((v).entryActuatorsClosed s a w.val)
    ∃ rank : Fin ((v).layerSource s a w.val).mesh.count → ℕ,
      ∃ factors : AssemblyRows.WeightFactors (I).Y.assembly rank,
        AssemblyCellBlocks.EntryChecks L W S factors := by
  intro L W S
  let layout := cellLayout s a
  let b := InstanceData.Reduction.Native.entries s a (v).shells (v).offset w.val
  let d := InstanceData.Reduction.Native.replayData s a w.val (v).reps b
  let meshEq := (v).sameMesh s a w.val
  let keys := (v).keyValues s a w.val
  let packed := (v).rowPackedSeeds s a w.val ((v).entryActuatorsClosed s a w.val)
  let u : (InstanceData.Reduction.certificate s).witness := ⟨(a).data w.val, reduction⟩
  let row := AssemblyEntryChecksNative.rowFamilyWitness s a w.val reduction
  have h := l.rangeReplay baseRow
  have test := AssemblyEntryChecksNative.entryChecks_of_static
    (c := c) (e := e) (m := m) layout (v).cellPlan (v).assembly
    (v).tree (v).treeInput l.query (rowFamilyInput s a) l.rank l.weightFactors
    w.val d meshEq keys packed
  have source := test rfl ((v).testCount_at s a w.val) rfl (nativeRowShiftWitness s u)
    (nativeRowWitness_matches s a w.val reduction) row
  have checked := source (fun K => by
    exact AssemblyEntryChecksNative.rowSource_native s a w.val (v).reps b reduction meshEq K)
  have result := checked h.1 h.2.1 h.2.2 ((p).entriesPass w).property
  obtain ⟨rank, factors, checks⟩ := result
  refine ⟨rank, factors, ?_⟩
  simpa only [L, W, S, layout, d, b, keys, packed, id_eq,
    TreeCandidate.Packed.entry, InputLayout.rowAxes, InputLayout.potentialAxes,
    InputLayout.rowBlockTables, InputLayout.rowSeeds, InputLayout.inputs,
    InputLayout.treeLayout, InputLayout.treeTables, InputLayout.treeCodes, InputLayout.layerSource,
    InputLayout.sameMesh, InputLayout.keyValues, cellLayout] using checks

theorem entryPairing_of_pass (inst : Instance.IsInstanceEntry (I).D (I).X)
    (basis : ∀ K : Fin (data₀).mesh.count,
      ((layout₀).energyTables z.radial z.height w.val data₀ meshEq₀ K).Matches rec₀)
    (range : ((v).nativeRange s a w.val l.query).Matches w.val)
    (cell : CellCalculusConditions (I).D (I).R) :
    PairingConditions (I).D (I).R (I).Y.assembly (I).Y.coupling.pairing
      (InRowRange (I).Y.rows) := by
  let gamma := l.gammaPass z.radial z.height z.pivotBasis rows
  let r := nativeRowShiftWitness s ⟨(a).data w.val,reduction⟩
  have checked := (v).pairing_of_witness s a l.gammaProjection z.radial z.height l.query gamma r
  have rowAt := nativeRowWitness_matches s a w.val reduction
  have withEnergy := checked rowAt basis
  have withRange := withEnergy range
  have pin : Instance.IsPinInstance layer₀ := by
    simpa only [InputLayout.inputs] using inst.pins
  have withPin := withRange pin
  have azimuth : (layer₀).azimuthOrder = ProfileKey.azimuthOrder := rfl
  have withAzimuth := withPin azimuth
  have nativeCell : CellCalculusConditions layer₀ rec₀ := by
    simpa only [InputLayout.inputs] using cell
  have result := withAzimuth nativeCell
  simpa only [InputLayout.inputs, AssemblyCellBlocks.Packed.CoverViews.rawEntries, InputLayout.treeLayout,
    InputLayout.treeTables, InputLayout.treeCodes, InputLayout.rowsLayout, InputLayout.layerSource,
    InputLayout.sameMesh, InputLayout.keyValues, cellLayout] using! result

section Quadrature

local notation "axes₀" => (v).cellPlan.axes layout₀ w.val data₀ meshEq₀
local notation "assembly₀" => AssemblyCellBlocks.decodeAssembly axes₀
  ((v).assembly.blockTables layout₀ w.val data₀ meshEq₀) (cellActuatorModel layer₀)
local notation "bounds₀" => (v).staticCrossBounds_onNativeLayer s a w.val assembly₀

theorem entryQuadrature_of_pass (parent : z.certificate.witness) (same : parent.val = w.val)
    (mesh : IsCellMesh (I).D.mesh) :
    (v).RowMapQuadratureMatches s a z.radial z.height z.pivotBasis (staticCrossDegree s) w.val bounds₀ := by
  have pass := z.entryPivotBasisPass parent
  rw [same] at pass
  have nativeMesh : IsCellMesh (layer₀).mesh := by
    simpa only [InputLayout.inputs] using mesh
  exact (v).rowQuadrature_at s a z.radial z.height z.pivotBasis (staticCrossDegree s)
    w.val bounds₀ reduction pass nativeMesh

end Quadrature

theorem entryFunctions_of_pass (H : CoverReplay c e m)
    (parent : z.certificate.witness) (same : parent.val = w.val)
    (inst : Instance.IsRowInstance (I).D (I).X.rowWeightMax)
    (rowFacts : RowConditions (I).D (I).R (I).Y.assembly)
    (cell : CellCalculusConditions (I).D (I).R) :
    RowFunctionalInputs (I).Y.assembly (I).Y.coupling := by
  let pair := z.pairLayout
  let check : (PairSurrogate.Native.reductionCertificate s a pair).witness :=
    ⟨w.val, same ▸ (z.pairPass parent).property⟩
  let passed := PairSurrogate.Native.pairingWitness s a pair check
  let modal := (PairSurrogate.Native.onReduction s a pair).modalFacts_of_witness
    ProfileKey.azimuthOrder passed (InstanceData.Reduction.Native.shape s ((a).data w.val))
    (fun c rs u => (H.hessian c rs u).2.2.2.1)
    (fun c rs u => (H.hessian c rs u).2.2.2.2.2)
    (fun c rs u => let h := H.hessian c rs u; ⟨h.2.1,h.2.2.1⟩)
  exact l.replayFunctions z.radial z.height z.pivotBasis rows pair passed.property modal
    inst rowFacts cell

attribute [local irreducible] withSecantCertificate sharedPrograms withOffset withEnclosure
  CellLayout.certificate ModeCoverNative.ChecksLayout.coverCertificate Region.Mem

theorem entryConditions_of_companionReplays (H : CoverReplay c e m)
    (parent : z.certificate.witness) (same : parent.val = w.val)
    (inst : Instance.IsInstanceEntry (I).D (I).X)
    (range : ((v).nativeRange s a w.val l.query).Matches w.val)
    (cell : CellCalculusConditions (I).D (I).R)
    (potential : AssemblyPotential.EntryReplay (I).Y)
    (treeRows : RowConditionsGiven I) :
    CellLayerEntryConditions (I).D (I).R (I).T (I).N.globalError (I).Y := by
  let r := nativeRowShiftWitness s ⟨(a).data w.val,reduction⟩
  let matching := nativeRowWitness_matches s a w.val reduction
  let mesh := inst.rows.values.mesh_valid
  obtain ⟨rank, factors, checks⟩ := z.installedEntryChecks l companions w
  let basis := z.entryNativeEnergyMatchesAt parent w.val same
  have secantPass :
      let cert := withSecantCertificate s (sharedPrograms s) (v).reps z.secants.layout
      IncludedAt ((a).data parent.val) cert.premise cert.conclusion :=
    z.entryEnclosurePass parent
  have coverPass :
      let cert := z.cover.coverCertificate (v).reps
      IncludedAt parent.val cert.premise cert.conclusion :=
    z.entryInstalledCoverPass parent
  rw [same] at secantPass coverPass
  have companion := (v).companionConditions_of_replays s a l.farField z.secants.layout H
    (z.entryCoverPass l companions w) ⟨secantPass, coverPass⟩ mesh potential
    (z.entryPairing_of_pass l companions w inst basis range cell) treeRows
  let rowFacts := checks.row_conditions inst.rows
  have functions := z.entryFunctions_of_pass l companions w H parent same inst.rows rowFacts cell
  have band := l.replayBand z.radial z.height z.pivotBasis rows
  have tail := l.replayTail z.radial z.height z.pivotBasis rows r matching mesh
  have quadrature := z.entryQuadrature_of_pass l companions w parent same mesh
  have rowMap := l.replayRowMap z.radial z.height z.pivotBasis rows range quadrature
  let plan := (v).treeLayout s a w.val
  let packed := (v).treeTables s a w.val
  let layout := TreeCandidate.leafLayout plan packed
  let leaves := TreeCandidate.leafTables plan packed
  have tree := TreeCandidate.leafTables_matches plan packed
  let eliminationPass := (p).eliminationPass w
  have eliminationTest := z.entryEliminationChecks l w.val eliminationPass.property
  have eliminationCell := eliminationTest cell
  have eliminationMesh := eliminationCell mesh
  have order : (I).D.azimuthOrder = (rowLayout s).rowShift.rows.azimuthOrder := by
    simpa only [InputLayout.inputs] using
      (show (layer₀).azimuthOrder = (rowLayout s).rowShift.rows.azimuthOrder from rfl)
  have eliminationOrder := eliminationMesh order
  have eliminationRange := eliminationOrder range
  have energy (K : Fin (data₀).mesh.count) :
      ((v).rowEnergy s a w.val z.radial z.height K).Matches rec₀ := by
    simpa only [InputLayout.rowEnergy] using! basis K
  have elimination := eliminationRange (by
    simpa only [InputLayout.inputs] using! energy)
  have assemble := (v).entryConditions_of_replays s a w.val z.radial z.height
    (rank := rank) (crossDegree := staticCrossDegree s) (weight := factors) (tree := layout) (raw := leaves)
  have withInst := assemble inst.rows companion
  have withChecks := withInst (by
    simpa only [InputLayout.rowAxes, InputLayout.potentialAxes, InputLayout.rowBlockTables,
      InputLayout.rowSeeds, InputLayout.inputs] using! checks)
  have withRows := withChecks functions
  have withBounds := withRows ((v).staticCrossBounds_onNativeLayer s a w.val _)
  have withBand := withBounds (by
    simpa only [InputLayout.rowAxes, InputLayout.potentialAxes, InputLayout.rowBlockTables,
      InputLayout.inputs, AssemblyCellBlocks.Packed.CoverViews.rawEntries] using! band)
  have withTail := withBand (by
    simpa only [InputLayout.rowAxes, InputLayout.potentialAxes, InputLayout.rowBlockTables,
      InputLayout.rowSeeds, InputLayout.inputs] using! tail)
  have withMap := withTail rowMap
  have withTree := withMap tree
  exact withTree elimination energy

end
end AlpogeBuckmaster.Translation.CellReduction.CellLayout
