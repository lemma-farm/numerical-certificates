import Translation.WeightEnclosureReductionReplay
import Translation.InstanceDataReductionSecantCertificate

namespace AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem InstanceData FourierReference
noncomputable section

/-- The cumulative numerical rows use the same reference, weight tables,
parameters and scalar values as the decoded paper fields. -/
theorem presentsEnclosure_of_witness
    (modes : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness),
        ExactModes (ProfileField.shapeParams c rs v.val) (ProfileField.givenJets c rs v.val).model)
    (regular : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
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
    (B : ReductionEntries (Parameters s)) (N : CoerciveNumbers) :
    PresentsEnclosure (sharedPrograms s) w.val (Reduction.decodedData s w.val reps D count B)
      (ReductionAdjoint.numbers s.base (Reduction.root s w.val) N) := by
  let direct := enclosureWitnessOfSecants s (sharedPrograms s) reps k w
  let base := baseWitness s (sharedPrograms s) direct
  have hess := hessianFacts_of_reference modes velocity s base
  have secants := secantBounds_of_witness modes regular agree velocity s (sharedPrograms s) reps k w D count B
  exact presentsEnclosure_of_sharedPrograms agree velocity s reps direct D count B N hess
    ⟨secants.ampGradW,secants.ampVort,secants.supVort⟩

/-- All enclosure inequalities follow from the finite residual certificate
on the original packed reduction data and its secant queries. -/
theorem checkedEnclosure_of_witness
    (modes : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness),
        ExactModes (ProfileField.shapeParams c rs v.val) (ProfileField.givenJets c rs v.val).model)
    (regular : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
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
    (B : ReductionEntries (Parameters s)) (N : CoerciveNumbers) :
    let d := Reduction.decodedData s w.val reps D count B
    let numbers := ReductionAdjoint.numbers s.base (Reduction.root s w.val) N
    ∀ q ∈ d.cert.params, InstanceSplit.EnclosureAdmissibleClauses (d.pieces q) (d.cert.period q)
      (d.bounds q) d.given d.givenHess numbers.epsSup numbers.epsGradSup numbers.ratio :=
  enclosure_of_reduction s (sharedPrograms s) reps
    (enclosureWitnessOfSecants s (sharedPrograms s) reps k w) D count N B
    (presentsEnclosure_of_witness modes regular agree velocity s reps k w D count B N)

end
end AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
