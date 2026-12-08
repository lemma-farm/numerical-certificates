import UpstreamNativeCellCheck
import UpstreamNativeScalarCheck
import Translation.CellReductionInstalledScalars

namespace AlpogeBuckmaster.Translation.CellReduction.CellLayout
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.CellReduction.Instantiation
open InstanceData.Reduction (Layout)
open InstanceData.Reduction.Native (Sources)
open WeightEnclosure.Cumulative (EnclosureChecks)
noncomputable section

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1600000 in
theorem cell_and_scalars {s : Layout n width c e m} {extra : ℕ} {l : Record s extra}
    (blocks : ScalarTail.Blocks s (Data s extra) degree terms) (src : Sources s (Data s extra))
    (z : CellLayout s extra l (scalarSources s extra blocks src))
    (w : (withScalars blocks src z).witness) :
    let I := z.input.inputs s z.source w.val
    EnclosureChecks I.D I.X I.N I.B ∧
      IsOffsetExpansionEntry I.D I.B.profile I.B.pressure I.B.adjointFields I.B.offset ∧
      Breakdown.CertCell.CellHypothesis I.D I.X I.R I.T I.N.globalError ∧
      CertificateClauses I.D.cert := by
  intro I
  let cellClaims (t : Tensor (Data s extra)) : Prop :=
    let J := z.input.inputs s z.source t
    EnclosureChecks J.D J.X J.N J.B ∧
      IsOffsetExpansionEntry J.D J.B.profile J.B.pressure J.B.adjointFields J.B.offset ∧
      Breakdown.CertCell.CellHypothesis J.D J.X J.R J.T J.N.globalError
  let scalarClaim (t : Tensor (Data s extra)) : Prop := CertificateClauses (z.input.inputs s z.source t).D.cert
  have fromCell : cellClaims (cellPass blocks src z w).val := z.checked (cellPass blocks src z w)
  have fromScalar : scalarClaim (scalarPass blocks src z w).val :=
    nativeInputs_certificate_checked s extra blocks z.programs z.source z.input z.secants (scalarPass blocks src z w)
  obtain ⟨prior, off, cell⟩ := Eq.mp (congrArg cellClaims (cellPass_val blocks src z w)) fromCell
  exact ⟨prior, off, cell, Eq.mp (congrArg scalarClaim (scalarPass_val blocks src z w)) fromScalar⟩

/-- info: 'AlpogeBuckmaster.Translation.CellReduction.CellLayout.cell_and_scalars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cell_and_scalars

end
end AlpogeBuckmaster.Translation.CellReduction.CellLayout
