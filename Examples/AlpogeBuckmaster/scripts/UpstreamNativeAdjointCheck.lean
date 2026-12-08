import UpstreamOffsetSymmetries
import Translation.CellReductionInstalledAdjoint
import Translation.AdjointDefectNativeSound

namespace AlpogeBuckmaster.Translation.CellReduction.CellLayout
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open InstanceData.Reduction (Layout)
open InstanceData.Reduction.Native (Sources AdjointDefectLayout adjoint_defects_of_nativeRows)
noncomputable section

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1700000 in
theorem adjoint_checked {s : Layout n width c e m} {extra : ℕ} {l : Record s extra}
    (blocks : ScalarTail.Blocks s (Data s extra) degree terms) (src : Sources s (Data s extra))
    (z : CellLayout s extra l (scalarSources s extra blocks src)) (rows : AdjointDefectLayout s (Data s extra))
    (w : (withAdjoint blocks src z rows).witness) :
    let I := z.input.inputs s z.source w.val
    ∀ j ∈ I.D.cert.adjointSet, AdjointDefect.AdjointDefectBounded I.D.cert j (I.B.adjointDefect j) :=
  adjoint_defects_of_nativeRows s z.source z.input rows (adjointRowsPass blocks src z rows w)
    (reductionPass blocks src z rows w) ProfileField.agreesWithPaper_of_witness OffsetEnclosure.profileSymmetries_checked

/-- info: 'AlpogeBuckmaster.Translation.CellReduction.CellLayout.adjoint_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adjoint_checked

end
end AlpogeBuckmaster.Translation.CellReduction.CellLayout
