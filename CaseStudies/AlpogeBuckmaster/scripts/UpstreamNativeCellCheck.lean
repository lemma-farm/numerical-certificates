import UpstreamInstalledCellCheck
import UpstreamNativeInputsCheck
import UpstreamPairSurrogateCheck
import Translation.InstanceDataReductionNativeCell
import Translation.InstanceDataReductionNativePair
import Translation.CellReductionInstalledTree
import Translation.CellReductionNativeInstalledPair

namespace AlpogeBuckmaster.Translation.CellReduction.CellLayout
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.CellReduction.Instantiation
open InstanceData.Reduction (Layout)
open InstanceData.Reduction.Native (entries replayData)
open WeightEnclosure.Cumulative (EnclosureChecks)
noncomputable section

attribute [local irreducible] withTreeCredit join Region.Mem replayData entries

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1800000 in
/-- The cell, offset and enclosure conclusions on the same seven-record
tuple, including the signed tree and the error budget shared with its numbers. -/
theorem checked {s : Layout n width c e m} {extra : ℕ} {record : Record s extra} {sources : InstanceData.Reduction.Native.Sources s (Data s extra)}
    (z : CellLayout s extra record sources) (w : z.certificate.witness) :
    let I := z.input.inputs s z.source w.val
    EnclosureChecks I.D I.X I.N I.B ∧
      IsOffsetExpansionEntry I.D I.B.profile I.B.pressure I.B.adjointFields I.B.offset ∧
      Breakdown.CertCell.CellHypothesis I.D I.X I.R I.T I.N.globalError := by
  intro I
  let cell := z.installedPass w
  let pair := z.pairPass w
  let B := entries s z.source z.input.shells z.input.offset w.val
  have h := native_inputs_offset s extra z.programs (installedCellSources s extra record sources)
    z.input z.secants (z.offsetPass w)
  have installed := installedNativeCell_of_witness (s := s) (extra := extra) record z.basis z.pivotBasis
    z.inverse sources z.input z.secants z.cover cell
  obtain ⟨facts,calculus,cont,uniform,bounds⟩ := installed
  obtain ⟨prior,_,offset⟩ := h
  have paired := PairSurrogate.Native.supportedReplayBudget_checked s z.source z.pairLayout pair z.input.reps B
    prior.instance_entry.pins facts.conditions
  have pairBudget := z.input.pair_budget_of_record s z.source w.val paired
  have slack := installedSlack_of_witness s z.source z.pairLayout pair
  let checks (u : Tensor (Data s extra)) :=
    ((z.source.cells.forReduction s z.source.reduction).pairSlack u).Checks
  have pass : checks w.val := Eq.mp (congrArg checks (z.pairPass_val w)) slack
  have positive := z.input.kappa_nonneg_of_slack s z.source w.val pass
  have cellHyp := z.input.cell_of_tree_credit s z.source z.credit z.installedPair w prior facts.order
    calculus pairBudget positive cont bounds uniform
  exact ⟨prior, offset, cellHyp⟩

/-- info: 'AlpogeBuckmaster.Translation.CellReduction.CellLayout.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checked

end
end AlpogeBuckmaster.Translation.CellReduction.CellLayout
