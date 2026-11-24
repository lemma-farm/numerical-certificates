import Translation.EnclosureChecks
import Translation.WeightEnclosureReductionChecked

namespace AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative

open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem InstanceData FourierReference

/-- Project the reduction witness from the same certificate that checked the
enclosure rows and secants. Both results use the original candidate tensor. -/
theorem enclosureChecks_of_witness
    (jetRegularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (modes : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness),
        ExactModes (ProfileField.shapeParams c rs v.val) (ProfileField.givenJets c rs v.val).model)
    (differentiable : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness),
        DifferentiableKeys (ProfileField.shapeParams c rs v.val) (ProfileField.givenJets c rs v.val).model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (velocity : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness),
        let P := ProfileField.shapeParams c rs v.val
        let J := (ProfileField.givenJets c rs v.val).model
        VelocityFormula P J ∧ ConjugateKeys P J ∧ FlipKeys P J)
    (s : Reduction.Layout n width c e m) (reps : Finset Label) (k : SecantLayout)
    (w : (withSecantCertificate s (sharedPrograms s) reps k).witness)
    (D : CellLayerData (Parameters s) (Fin c) e m) (count : D.mesh.count = n)
    (N : CoerciveNumbers) (B : ReductionEntries (Parameters s)) :
    EnclosureChecks (Reduction.decodedData s w.val reps D count B) (Reduction.instanceData s w.val)
      (ReductionAdjoint.numbers s.base (Reduction.root s w.val) N)
      (ReductionAdjoint.reduction s.base (Reduction.root s w.val) B) := by
  let direct := enclosureWitnessOfSecants s (sharedPrograms s) reps k w
  let base := baseWitness s (sharedPrograms s) direct
  obtain ⟨reduction, instanceEntry, modeClass⟩ :=
    Reduction.instance_of_witness jetRegularity agree s base reps D count N B
  exact ⟨reduction, instanceEntry, modeClass,
    checkedEnclosure_of_witness modes differentiable agree velocity s reps k w D count B N⟩

end AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
