import Translation.TreeRowNativeReplayProgram
import Translation.NativeRowConditionsGiven
import Translation.TreeRowNativeBasicInstalled
import Translation.TreeRowNativeDerivedInstalled
import Translation.TreeRowNativeFluxPlan
import Translation.TreeRowNativeNormalInstalled
import Translation.TreeGaugeNativeDictionary

namespace AlpogeBuckmaster.Translation.TreeRowNative
open NumericalCertificates Breakdown.CertCell CellCalculus Assembly
open Breakdown.CellCert.CellCoordinates (keyOf)
open TreeCandidate.Program TreeCandidate.Static
open CellCalculusRecord (FiniteLayout NativePivotBases)
open private axis_eq from Translation.CellCalculusLayout
noncomputable section
set_option hygiene false
set_option maxRecDepth 2400
set_option maxHeartbeats 1400000

variable {shift : RowShift.Layout n} {l : FiniteLayout P shift k} {p : TreeCandidate.Static.Plan l}
  {q : KeyTable P shift p.keys} {z : Plan p} {g : TreeGaugePhysical.NativeLayout p q}
variable (tree : Values P p.Data) (m : Sources z P) (basis : NativePivotBases P shift)
  (data : ∀ K b, ReasonReplayData z g K b)

local notation "idCell" => (.ret (.cons .here .nil) : Values P P)
variable (w : (Plan.reasonCertificate idCell tree m basis data).witness)
  (D : CellLayerData k C e j) (same : l.toLayout.mesh w.val = D.mesh)
  (K : Fin D.mesh.count) (b : PaperVar l w.val D same K)
local notation "R₀" => l.decodeWithPins w.val D same
local notation "D₀" => l.withCharges w.val D same
local notation "J" => nativeCell l w.val D same K
local notation "d" => datumEquiv l w.val D same K b
local notation "keys" => q.values l w.val p D same
local notation "raw" => TreeCandidate.Packed.tables (p.realize w.val D same keys)
  (p.codes w.val D same keys) (read tree w.val)
local notation "W" => TreeRowConditions.decodeRows _ raw (z.decode w.val D same m w.val keys raw)

/-- Every installed row reason replays against the same tree and cell datum
that the input decoder reads. -/
theorem Plan.accounted_of_witness
    (cell : CellCalculusConditions D₀ R₀)
    (mesh : IsCellMesh (l.toLayout.mesh w.val))
    (axis : ((l.toLayout.mesh w.val).box J).r₁ = 0 ↔ (shift.mesh.cells J).axis = true)
    (basisPass : IncludedAt w.val (l.toLayout.pivotBasisCertificate basis).premise
      (l.toLayout.pivotBasisCertificate basis).conclusion)
    (gw : (g.withDictionary tree).witness) (gwVal : gw.val = w.val) :
    (W).Accounted K b := by
  have valid := cell.layouts_valid K
  have passed := Plan.reasonPassed idCell tree m basis data w J d
  let part := Plan.reasonPartPass idCell tree m basis data w
  let columns := q.columnMap l idCell
  have dict : ∀ i, KeyColumns.Matches (columns i) w.val ((keys).dictionary i) :=
    fun i c => q.columnMap_at l idCell w.val D same i c
  have canon : ∀ i, CanonicalKey ((keys).dictionary i) := fun i =>
    (q.dictionary i).canonical l w.val D same (datumKey_canonical l w.val D same)
  let gauge : (g.withDictionary tree).witness := ⟨w.val, gwVal ▸ gw.property⟩
  have uniq : Function.Injective (keys).dictionary := g.dictionary_unique tree gauge D same
  let L := ((R₀).layouts K).layout b.1.1
  have finish : TreeRowConditions.ReasonChecks W K b L.relationRow ((W).reason K b) → (W).Accounted K b :=
    TreeRowConditions.accounted_of_checks W K b (fun _ _ => rfl) valid
  cases h : data J d with
  | key choice parts addr tag =>
    exact finish (keyReasonChecks z q idCell tree m w.val D same K b choice parts addr tag
      (by simpa only [h, ReasonReplayData.regions, columns] using! passed))
  | split t f origin tag =>
    have keyAddr : (keys).dictionary f.origin = keyOf L b.2 := by
      have link := g.dictionary_key tree gauge D same J d
      change (keys).dictionary (g.address J d) = TreeGauge.rowKey R₀ (paperDatum l w.val D same J d) at link
      rw [paperDatum_at_native l w.val D same K b] at link
      rw [origin]
      exact link
    exact SplitPlan.accounted_of_passes z columns idCell tree m w.val D same K b keys f tag keyAddr dict canon uniq
      (by simpa only [h, ReasonReplayData.regions, columns] using! passed)
  | flux f tag =>
    exact finish (f.checks_of_passes z columns idCell tree m w.val D same K b keys tag mesh dict
      (by simpa only [h, ReasonReplayData.regions, columns] using! passed) L.relationRow)
  | derived count order used tag =>
    exact finish (z.derivedChecks_of_passes tree m basis w.val D same keys K b order used tag
      axis (mesh.box_valid J) basisPass (by simpa only [h, ReasonReplayData.regions, columns] using! passed))
  | normal degree f tag =>
    exact normalAccounted_of_passes z idCell tree m w.val D same keys K b f tag valid mesh
      (by simpa only [h, ReasonReplayData.regions, columns] using! passed)
  | leaf conj source parts tag =>
    exact finish (leafReasonChecks z q idCell tree m w.val D same K b part rfl conj source parts tag
      (passed (leafRegion p J d source conj parts)
        (by simp only [h, ReasonReplayData.regions, List.mem_cons_self]) 1 zero_lt_one))
  | unused tag =>
    exact finish (unusedReasonChecks z q idCell tree m w.val D same K b part rfl tag
      (by simpa only [h, ReasonReplayData.regions, columns] using! passed))

/-- Use the checked row-shift geometry for every datum of the same row plan. -/
theorem Plan.accountedRows_of_witness
    (row : (RowShift.certificate shift).witness)
    (rowData : row.val = l.toLayout.rowData w.val)
    (cell : CellCalculusConditions D₀ R₀) (mesh : IsCellMesh D.mesh)
    (basisPass : IncludedAt w.val (l.toLayout.pivotBasisCertificate basis).premise
      (l.toLayout.pivotBasisCertificate basis).conclusion)
    (gw : (g.withDictionary tree).witness) (gwVal : gw.val = w.val) :
    TreeRowConditions.DecodedReasons (D := D₀) (R := R₀) (p.realize w.val D same keys)
      raw (z.decode w.val D same m w.val keys raw) := by
  intro K b
  have validMesh : IsCellMesh (l.toLayout.mesh w.val) := same.symm ▸ mesh
  let i := nativeCell l w.val D same K
  let atAxis (u : Tensor (RowShift.Data shift)) := ((CellCalculusLayout.mesh shift u).box i).r₁ = 0
  have axis : ((l.toLayout.mesh w.val).box i).r₁ = 0 ↔ (shift.mesh.cells i).axis = true :=
    (Iff.of_eq (congrArg atAxis rowData.symm)).trans (axis_eq shift row i)
  exact Plan.accounted_of_witness tree m basis data w D same K b cell validMesh axis basisPass gw gwVal

end
end AlpogeBuckmaster.Translation.TreeRowNative
