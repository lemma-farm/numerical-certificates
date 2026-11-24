import Translation.AssemblyGammaNativeSchedule
import Translation.AssemblyGammaNativeRangeChecks
import Translation.AssemblyGammaNativeModeRegions
import Translation.AssemblyGammaNativeRangeInstalled
import Translation.CellReductionNativeActuators
import Translation.InstanceDataReductionNativeRows

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly
open Breakdown.CellCert.CellAnalysis
open AssemblyCellBlocks AssemblyCellBlocks.Packed AssemblyGamma AssemblyElimination
open CellCalculusRecord (FiniteLayout project)
open CellCalculusRecord.FiniteLayout (basisDegree)
open private rangeSize gammaKeptMap sourceRegions from Translation.AssemblyGammaNativeSchedule
noncomputable section
set_option maxRecDepth 2600
set_option maxHeartbeats 1100000
set_option hygiene false
set_option quotPrecheck false
set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.FiniteLayout.withCharges

variable {n width c e m terms : ℕ} {P : TensorTy}
variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
local notation "k" => parameters s
local notation "shift" => (rowLayout s).rowShift
local notation "L₀" => a.cells.forReduction s a.reduction

variable (pr : NativeProjections P shift k)
variable (radial height : ∀ K : Fin n, Values P (EnergyLeaf.BasisCoefficients (basisDegree shift K)))
variable (query : TreeGaugePhysical.Queries P (L₀).embeddingCount terms v.tree.keys)

variable (w : (v.gammaCertificate s a pr radial height query).witness)
local notation "D₀" => replayData s a w.val v.reps (entries s a v.shells v.offset w.val)
local notation "same" => cellMesh s a w.val v.reps (entries s a v.shells v.offset w.val)
local notation "Q" => (L₀).withCharges w.val D₀ same
local notation "R₀" => (L₀).decodeWithPins w.val D₀ same
local notation "J" => fun K : Fin (D₀).mesh.count => (K.cast (congrArg CellMesh.count (same)).symm : Fin n)
local notation "L" => v.cellPlan.axes L₀ w.val D₀ same
local notation "tables" => v.assembly.blockTables L₀ w.val D₀ same
local notation "P₀" => (L₀).profiles w.val Q same
local notation "keys₀" => v.keys.values L₀ w.val v.tree D₀ same
local notation "range" => nativeRangeFromPlan v.tree v.treeInput w.val D₀ same keys₀ v.rowPlan v.rowSources query
local notation "cols" => nativeRangeColumns v.tree v.treeInput w.val D₀ same keys₀
local notation "A" => decodeAssembly L tables (AssemblyRows.cellActuatorModel Q)
local notation "gammaTable₀" => AssemblyCouplingPacked.gammaTable (v.assembly.couplingLayout L₀ w.val D₀ same) w.val
local notation "G" => (AssemblyCouplingPacked.decode (v.assembly.couplingLayout L₀ w.val D₀ same) w.val).pairing
local notation "T₀" => TreeCandidate.decode (v.treeLayout s a w.val) (v.treeTables s a w.val)
local notation "rows" => TreeRowConditions.decodeRows (v.treeLayout s a w.val)
  (v.treeTables s a w.val) (v.rowsLayout s a w.val)
local notation "columns₀" => rowColumns (D := Q) (R := R₀) (T := T₀) rows cols

private theorem gammaTest {r : Region P (NativeCertificate.Tests (v.gammaWidth s a))}
    (h : r ∈ v.gammaRegions s a pr radial height query) :
    NativeCertificate.Tested r w.val :=
  NativeCertificate.tested_of_witness _ w h

private theorem nativePart (K : Fin n) {r : Region P (NativeCertificate.Tests (v.gammaWidth s a))}
    (h : r ∈ NativeCertificate.weakForm (gammaKeptMap s a v radial height query K) ::
      (sourceRegions s a v K ++ nativeModeRegions L₀ v.assembly pr K)) :
    NativeCertificate.Tested r w.val := by
  apply gammaTest s a v pr radial height query w
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨K, List.mem_finRange _, h⟩))

private theorem sourceTests (K : Fin (D₀).mesh.count) (ι : AssemblyGamma.Label) (hb : ι ∈ (D₀).mesh.band K)
    (i : CellVars Q R₀ K) (j : Fin 12) :
    reference ((D₀).mesh.box K) ((bandFields L tables K).pairing ι i j) = (P₀).source K ι i j := by
  let index := (L).var K i
  let residual := nativeSourceResidual L₀ v.assembly (J K) ι index j
  have label : ι ∈ ((shift).mesh.cells (J K)).band := (band_at_native L₀ w.val D₀ same K) ▸ hb
  have h : NativeCertificate.vanish residual ∈ sourceRegions s a v (J K) := by
    apply List.mem_flatMap.mpr
    refine ⟨ι, by simpa only [Finset.mem_toList] using label, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨index,List.mem_finRange _,?_⟩
    exact List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩
  exact source_of_vanish L₀ v.assembly w.val D₀ same K ι j i
    (NativeCertificate.vanish_sound residual w.val
      (nativePart s a v pr radial height query w (J K) (List.mem_cons_of_mem _ (List.mem_append_left _ h))))

set_option maxHeartbeats 1800000 in
private theorem keptRead (matching : (range).Matches w.val) (mesh : IsCellMesh (D₀).mesh)
    (basis : ∀ K : Fin (D₀).mesh.count,
      ((L₀).energyTables radial height w.val D₀ same K).Matches R₀)
    (K : Fin (D₀).mesh.count) :
    read (gammaKeptMap s a v radial height query (J K)) w.val =
      keptTable (D := Q) (R := R₀) P₀ K A (G K) (columns₀ K) := by
  have value := nativeRangeKept_read v.tree v.treeInput w.val D₀ same keys₀
    v.rowPlan v.rowSources query v.assembly K matching (mesh.box_valid K)
    radial height (basis K)
  simpa only [gammaKeptMap, nativeRangeFromPlan, nativeInputRange, rangeSize,
    InputLayout.treeLayout, InputLayout.treeTables, InputLayout.treeCodes, InputLayout.rowsLayout,
    InputLayout.layerSource, InputLayout.sameMesh, InputLayout.keyValues, cellLayout] using! value

set_option maxHeartbeats 1800000 in
private theorem keptTests (matching : (range).Matches w.val) (mesh : IsCellMesh (D₀).mesh)
    (basis : ∀ K : Fin (D₀).mesh.count,
      ((L₀).energyTables radial height w.val D₀ same K).Matches R₀)
    (K : Fin (D₀).mesh.count) :
    AssemblyCellBlocks.Passes (AssemblyElimination.weakForm (rangeSize s a v (J K)))
      (keptTable (D := Q) (R := R₀) P₀ K A (G K) (columns₀ K)) := by
  let i := J K
  have size : rangeSize s a v i ≤ v.gammaWidth s a :=
    (Finset.le_sup (f := rangeSize s a v) (Finset.mem_univ i)).trans (le_max_right _ _)
  have compared := NativeCertificate.weakForm_sound (gammaKeptMap s a v radial height query i) w.val size
    (nativePart s a v pr radial height query w i List.mem_cons_self)
  exact Eq.mp (congrArg (AssemblyCellBlocks.Passes (AssemblyElimination.weakForm (rangeSize s a v i)))
    (keptRead s a v pr radial height query w matching mesh basis K)) compared

set_option maxHeartbeats 1800000 in
/-- A passing certificate supplies the paper pairing conditions for the very
same assembly, common gamma data, and signed row range. -/
theorem InputLayout.pairing_of_witness (row : (RowShift.certificate shift).witness)
    (rowData : row.val = (L₀).toLayout.rowData w.val)
    (basis : ∀ K : Fin (D₀).mesh.count,
      ((L₀).energyTables radial height w.val D₀ same K).Matches R₀)
    (rangeChecked : (range).Matches w.val)
    (pin : Instance.IsPinInstance Q)
    (azimuth : (Q).azimuthOrder = ProfileKey.azimuthOrder)
    (cell : CellCalculusConditions Q R₀) :
    PairingConditions Q R₀ A G (InRowRange (D := Q) (R := R₀) (T := T₀) rows) := by
  have hb := v.pinBulkChecks_of_tested s a w.val (v.gammaWidth s a)
    (fun r hr => gammaTest s a v pr radial height query w (List.mem_append_left _ (List.mem_append_right _ hr)))
  have hband := v.pinBandChecks_of_tested s a w.val (v.gammaWidth s a)
    (fun r hr => gammaTest s a v pr radial height query w (List.mem_append_right _ hr))
  have bulk := v.pinBulk_of_checks s a w.val hb
  have band := v.pinBand_of_checks s a w.val azimuth hband
  have order : 0 < (D₀).azimuthOrder := by
    change 0 < (Q).azimuthOrder
    rw [azimuth]
    decide
  obtain ⟨hp, hband⟩ := PairSurrogate.gammaProfiles_on_record L₀ w.val D₀ same pin order bulk band
  let g := gammaTable₀
  let projection := ((pr.views L₀ w.val D₀ same).decode w.val)
  have checked := checks_of_mode_tests L₀ v.assembly pr w.val D₀ same row rowData pin.mesh_valid columns₀
    (le_max_left _ _)
    (fun K r hr => nativePart s a v pr radial height query w K (List.mem_cons_of_mem _ (List.mem_append_right _ hr)))
    (keptTests s a v pr radial height query w rangeChecked pin.mesh_valid basis)
    (sourceTests s a v pr radial height query w)
  have result := pairing_on_rows (D := Q) (R := R₀) (T := T₀) L tables
    (AssemblyRows.cellActuatorModel Q) rows g P₀ projection cols pin.mesh_valid cell hp hband checked
  simpa only [AssemblyCouplingPacked.decode, g] using! result

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
