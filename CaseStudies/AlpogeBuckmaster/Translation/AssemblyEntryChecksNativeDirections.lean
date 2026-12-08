import Translation.AssemblyGammaNativeRangeHead
import Translation.AssemblyGammaNativeRangeRowAlignment
import Translation.AssemblyEntryChecksNativeBlockSources

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly AssemblyBlindness
open AssemblyGamma TreeGaugePhysical AssemblyCellBlocks AssemblyCellBlocks.Packed
open CellCalculusRecord (FiniteLayout)
open private gatherOn gatherOn_read from Translation.TreeGaugeDirectionMaps
open private cellAddress from Translation.TreeGaugeDirections
open private embeddingAddress from Translation.AssemblyGammaNativeRangeInputs
noncomputable section

variable {shift : RowShift.Layout n} (l : FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (p : CellPlan n) (t : TreeCandidate.Static.Plan l)
    (tree : Values P t.Data) (q : TreeGaugePhysical.Queries P l.embeddingCount terms t.keys) (keys : t.KeyValues)
local notation "Q" => l.withCharges w D same
local notation "Entry₀" => l.decodeWithPins w D same
local notation "L" => p.axes l w D same
local notation "idx" => TreeRowNative.nativeCell l w D same
local notation "plan" => t.realize w D same keys
local notation "codes" => t.codes w D same keys
local notation "Tree₀" => TreeCandidate.Packed.entry plan codes (read tree w)

/-- Reuse the exact gauge directions of the signed tree in native cell order. -/
def gaugeView (K : Fin D.mesh.count) : Values P (CMat ((L).cell K).vars (Tree₀).gauge.count) :=
  nativeGaugeTable t tree q (idx K)

private theorem nativeLabelWidth (K : Fin D.mesh.count) :
    Fintype.card (D.mesh.resolved K) = nativeLabelCount shift (idx K) :=
  (Fintype.card_congr (nativePaperLabel (l := l) w D same K)).trans (Fintype.card_fin _)

/-- Read each head column in the resolved-label enumeration used by the
assembly test. -/
def headView (K : Fin D.mesh.count) :
    Values P (CMat ((L).cell K).vars (Fintype.card (D.mesh.resolved K))) :=
  gatherOn tree (nativeHeadTable l q (idx K)) id
    (Fin.cast (nativeLabelWidth l w D same K))

def DirectionAddresses (K : Fin D.mesh.count) : Prop :=
  ∀ v : CellVars Q Entry₀ K,
    let i := embeddingAddress l (idx K) (nativePaperRow w D same K v)
    (q.address i).1 = (cellAddress (R := Entry₀) K v).1 ∧
      addressKey keys.dictionary (q.address i) = (cellAddress (R := Entry₀) K v).2

set_option maxHeartbeats 1200000 in
theorem gaugeView_eval (unique : Function.Injective keys.dictionary) (faces : q.Matches w keys.dictionary)
    (K : Fin D.mesh.count) (address : DirectionAddresses l w D same t q keys K) :
    read (gaugeView l w D same p t tree q keys K) w = gaugeTable Tree₀ K ((L).var K) := by
  funext o
  let i : Fin ((L).cell K).vars := o 0
  let j : Fin (Tree₀).gauge.count := o 1
  have eta : pairCoord i j = o := by funext h; fin_cases h <;> rfl
  rw [← eta]
  let v := ((L).var K).symm i
  have hId : nativePaperRow w D same K v = i := by
    rw [nativePaperRow_eq]
    exact ((L).var K).apply_symm_apply i
  have evaluated := nativeGaugeTable_paper w D same tree w keys q unique faces K address v j
  rw [hId] at evaluated
  exact evaluated

set_option maxHeartbeats 1200000 in
theorem headView_eval (faces : q.Matches w keys.dictionary)
    (K : Fin D.mesh.count) (address : DirectionAddresses l w D same t q keys K) :
    read (headView l w D same p t tree q K) w =
      headTable Q Entry₀ K ((L).var K) (Fintype.equivFin (D.mesh.resolved K)) := by
  funext o
  let i : Fin ((L).cell K).vars := o 0
  let j : Fin (Fintype.card (D.mesh.resolved K)) := o 1
  have eta : pairCoord i j = o := by funext h; fin_cases h <;> rfl
  rw [← eta]
  refine (gatherOn_read tree (nativeHeadTable l q (idx K)) id
    (Fin.cast (nativeLabelWidth l w D same K)) w i j).trans ?_
  let v := ((L).var K).symm i
  let label := (Fintype.equivFin (D.mesh.resolved K)).symm j
  have hId : nativePaperRow w D same K v = i := by
    rw [nativePaperRow_eq]
    exact ((L).var K).apply_symm_apply i
  have column : nativePaperLabel (l := l) w D same K label =
      j.cast (nativeLabelWidth l w D same K) := by
    apply Fin.ext
    rw [nativePaperLabel_val]
    simp only [label, Equiv.apply_symm_apply, Fin.val_cast]
  have eq := nativeHeadTable_paper w D same w keys q faces K address v label
  rw [hId, column] at eq
  exact eq

end
end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
