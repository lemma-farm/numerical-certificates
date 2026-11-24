import Translation.AssemblyEntryChecksNativeViews
import Translation.AssemblyEntryChecksNativeRemainder
import Translation.AssemblyEntryChecksNativeDirections
import Translation.AssemblyEntryChecksNativeTailViews

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly AssemblyRows
open AssemblyCellBlocks AssemblyCellBlocks.Packed AssemblyGamma TreeGaugePhysical
open CellCalculusRecord (FiniteLayout)
noncomputable section

variable {shift : RowShift.Layout n} (l : FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k (Fin c) e m) (same : l.toLayout.mesh w = D.mesh)
    {p : CellPlan n} (v : p.Inputs P l.rowCount k) (t : TreeCandidate.Static.Plan l)
    (tree : Values P t.Data) (q : TreeGaugePhysical.Queries P l.embeddingCount terms t.keys)
    (keys : t.KeyValues) (row : Values P (RowFamily.Data shift.rows))
local notation "Q" => l.withCharges w D same
local notation "R" => l.decodeWithPins w D same
local notation "L" => p.axes l w D same
local notation "W" => v.blockTables l w D same
local notation "block" => packedBlockView l w D same v
local notation "idx" => TreeRowNative.nativeCell l w D same
local notation "plan" => t.realize w D same keys
local notation "codes" => t.codes w D same keys
local notation "Tree₀" => TreeCandidate.Packed.entry plan codes (read tree w)
local notation "cs" => fun (i : Fin D.mesh.count) => v.codes (idx i)

def calculated (K : Fin D.mesh.count) : NativeCalculated l w D same p Tree₀ K :=
  let order := (Fintype.equivFin (D.mesh.resolved K)).symm
  let J := idx K
  let axis := (shift.mesh.cells J).axis
  let wall := l.toLayout.endpoints J
  { remainder := nativeRemainder L block cs shift.rows row K J (fun j => (order j).val) wall axis
    tail := fun j => packedTailView l w D same v K (order j)
    gauge := gaugeView l w D same p t tree q keys K
    head := headView l w D same p t tree q K }

set_option maxHeartbeats 1400000 in
theorem calculated_matches (s : PackedSeeds P L Tree₀) (K : Fin D.mesh.count)
    (u : (RowShift.certificate shift).witness) (hs : u.val = l.toLayout.rowData w)
    (source : (RowFamily.certificate shift.rows).witness)
    (rowLink : RowSource (D := Q) shift.rows row K (idx K) w source)
    (unique : Function.Injective keys.dictionary) (faces : q.Matches w keys.dictionary)
    (address : DirectionAddresses l w D same t q keys K)
    (ownership : MatchesOwnership (decodeEntries L W (s.decode w)).assembly K
      (Fintype.equivFin (TestedIndex Q K)).symm) :
    CalculatedMatches l w D same v s K (calculated l w D same v t tree q keys row K) := by
  let order := (Fintype.equivFin (D.mesh.resolved K)).symm
  let J := idx K
  let axis := (shift.mesh.cells J).axis
  let wall := l.toLayout.endpoints J
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact nativeRemainder_eval L block cs shift.rows row K J w (s.decode w) source rowLink
      order wall axis (tailWallView_eval l w D same K)
      (tailAxisView_eq l w D same K u hs) (rowDictionary_range L block cs K w (s.decode w) ownership)
  · intro j
    exact packedTailView_eval l w D same v K (s.decode w) u hs (order j)
  · exact gaugeView_eval l w D same p t tree q keys unique faces K address
  · exact headView_eval l w D same p t tree q keys faces K address

def calculatedCells (s : PackedSeeds P L Tree₀) (rank : Fin D.mesh.count → ℕ)
    (factorInput : Values P (CVec (weightFactorWidth L rank))) :
    ∀ K, CellMaps P (cellShape (T := Tree₀) L rank K) :=
  fun K => cellViews l w D same v s rank factorInput K (calculated l w D same v t tree q keys row K)

set_option maxHeartbeats 1500000 in
theorem entryChecks_of_calculated_cells (s : PackedSeeds P L Tree₀) (rank : Fin D.mesh.count → ℕ)
    (factorInput : Values P (CVec (weightFactorWidth L rank)))
    (u : (RowShift.certificate shift).witness) (hs : u.val = l.toLayout.rowData w)
    (source : (RowFamily.certificate shift.rows).witness)
    (rowLink : ∀ K, RowSource (D := Q) shift.rows row K (idx K) w source)
    (unique : Function.Injective keys.dictionary) (faces : q.Matches w keys.dictionary)
    (address : ∀ K, DirectionAddresses l w D same t q keys K)
    (pass : ∀ K, (calculatedCells l w D same v t tree q keys row s rank factorInput K).Passes w) :
    EntryChecks L W (s.decode w) (weightFactors L rank factorInput w (s.decode w) W) := by
  let cells := calculatedCells l w D same v t tree q keys row s rank factorInput
  have included (K : Fin D.mesh.count) : (cells K).Passes w := pass K
  apply checked cells
  · intro K
    have ho := (included K).ownership
    change OwnershipChecks (read (ownerKeys L block cs K) w) (read (expectedKeys L block K) w) at ho
    rw [ownerKeys_eval L block cs (s.decode w) w K, expectedKeys_eval L block K w] at ho
    exact cellViews_matches l w D same v s rank factorInput K _
      (calculated_matches l w D same v t tree q keys row s K u hs source
        (rowLink K) unique faces (address K) ho)
  · exact included

end
end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
