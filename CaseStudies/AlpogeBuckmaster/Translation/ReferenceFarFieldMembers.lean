import Translation.ReferenceFarField
import Translation.ProfileHessianMembers

namespace AlpogeBuckmaster.Translation.FarField

open NumericalCertificates ComplexNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Assembly
open ReferenceInstantiation (chart members)
open private fieldWitness from Translation.FourierReferenceCandidate

noncomputable section

/-- The exterior checks on a single packed reference prove the paper's
far-field clause. Fourier facts about the decoded keys are supplied by the
paper's analytic Fourier development. -/
theorem farFieldConditions_of_reference
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (w : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs w.val)
    (facts : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (w : (ProfileField.certificate c rs).witness),
        let P := ProfileField.shapeParams c rs w.val
        let D := (ProfileField.givenJets c rs w.val).model
        FourierReference.ConjugateKeys P D ∧ FourierReference.FlipKeys P D ∧
          FourierReference.ExactModes P D ∧ FourierReference.HessianWaves P D)
    (s : InstantiationCandidate.Layout n)
    (input : TensorMap [CVec width] [ReferenceInstantiation.Data s]) (b : ReferenceBounds width c e m)
    (w : (ReferenceInstantiation.certificate s).witness)
    (v : (FarField.certificate (onReference s input b)).witness)
    (shared : input.eval (.cons v.val .nil) = .cons w.val .nil)
    (reps : Finset (ℤ × ℤ)) (ambient : CellLayerData s.base.base.rowShift.shift.chart.parameters C e m)
    (count : ambient.mesh.count = n) :
    FarFieldConditions (withExteriorCharges (onReference s input b) v.val
      (ReferenceInstantiation.decodedData s w.val reps ambient count))
      (decode (onReference s input b) v.val) := by
  let r := fieldWitness s w
  have ⟨conj, flip, modes, waves⟩ := facts (chart s) (members s) r
  apply farFieldConditions_of_reference_replays s input b w v shared reps ambient count
    (agree (chart s) (members s) r) (ProfileField.representativeHessians (chart s) (members s) r (fun _ => 0))
    conj flip modes waves

end
end AlpogeBuckmaster.Translation.FarField
