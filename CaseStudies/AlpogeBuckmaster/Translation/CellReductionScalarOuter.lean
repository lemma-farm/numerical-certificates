import Translation.CellReductionScalarEvaluator
import Translation.InstanceDataNativeScalarDomain
import Translation.InstanceDataReductionNativeInputs

namespace AlpogeBuckmaster.Translation.CellReduction

open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation
open InstanceData.Reduction (Layout parameters)
open InstanceData.Reduction.Native (Sources InputLayout)

noncomputable section

set_option maxHeartbeats 950000 in
/-- The outer scalar field uses the certificate of the exact seven-record
input, with the mode class and given shape recovered from its reduction. -/
theorem certificate_of_scalar_witness
    (s : Layout n width c e m) (extra : ℕ)
    (blocks : ScalarTail.Blocks s (Data s extra) degree terms)
    (a : Programs (Data s extra) n (parameters s))
    (src : Sources s (Data s extra)) (v : InputLayout s (scalarSources s extra blocks src))
    (secants : SecantTable s.weights.bounds.labels)
    (w : (withScalarChecks s extra blocks a v.reps secants src v.shells v.offset).witness)
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : OffsetEnclosure.Agrees) (symmetries : OffsetEnclosure.ProfileSymmetries) :
    CertificateClauses (v.inputs s (scalarSources s extra blocks src) w.val).D.cert := by
  let source := scalarSources s extra blocks src
  let scalar := instanceOfScalarChecks s extra blocks a v.reps secants src v.shells v.offset w
  let nums := ReductionNumbers.decode s.base (InstanceData.Reduction.root s (source.data w.val)) v.globalError w.val
  obtain ⟨domain, base⟩ := InstanceData.Reduction.Native.scalarDomain_of_prefix s source w.val scalar
    (scalarInstancePrefix_value s extra blocks a v.reps secants src v.shells v.offset w)
    v.reps v.shells v.offset v.globalError regularity agree
  obtain ⟨F, _, _, _⟩ := base.base.given_shape
  change CertificateClauses (v.inputs s source w.val).D.cert
  rw [v.layer_eq s source w.val]
  exact certificateClauses_of_scalarAndOffsetChecks s extra blocks a v.reps secants src v.shells v.offset w
    regularity agree symmetries F nums domain base.base.instantiation

end
end AlpogeBuckmaster.Translation.CellReduction
