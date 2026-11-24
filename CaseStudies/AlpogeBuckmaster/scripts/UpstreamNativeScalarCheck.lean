import UpstreamOffsetSymmetries
import Translation.CellReductionScalarOuter

namespace AlpogeBuckmaster.Translation.CellReduction

open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open InstanceData.Reduction (Layout parameters)
open InstanceData.Reduction.Native (Sources InputLayout)
open Breakdown.CellReduction.Instantiation

noncomputable section

/-- A passing native tensor supplies the paper's outer certificate field on
the same decoded input that supplies its mesh, tree, assembly and entries. -/
theorem nativeInputs_certificate_checked
    (s : Layout n width c e m) (extra : ℕ)
    (blocks : ScalarTail.Blocks s (Data s extra) degree terms)
    (a : Programs (Data s extra) n (parameters s))
    (src : Sources s (Data s extra)) (v : InputLayout s (scalarSources s extra blocks src))
    (secants : SecantTable s.weights.bounds.labels)
    (w : (withScalarChecks s extra blocks a v.reps secants src v.shells v.offset).witness) :
    CertificateClauses (v.inputs s (scalarSources s extra blocks src) w.val).D.cert :=
  certificate_of_scalar_witness s extra blocks a src v secants w
    ProfileField.givenJets_model_valid ProfileField.agreesWithPaper_of_witness
    OffsetEnclosure.profileSymmetries_checked

/-- info: 'AlpogeBuckmaster.Translation.CellReduction.nativeInputs_certificate_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nativeInputs_certificate_checked

end
end AlpogeBuckmaster.Translation.CellReduction
