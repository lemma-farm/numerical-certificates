import UpstreamFourierCheck
import Translation.EnclosureInstanceIntegration

namespace AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative

open Breakdown Breakdown.CertCell Breakdown.CellLayerSystem InstanceData FourierReference

theorem enclosureChecks_checked
    (s : Reduction.Layout n width c e m) (reps : Finset Label) (k : SecantLayout)
    (w : (withSecantCertificate s (sharedPrograms s) reps k).witness)
    (D : CellLayerData (Parameters s) (Fin c) e m) (count : D.mesh.count = n)
    (N : CoerciveNumbers) (B : ReductionEntries (Parameters s)) :
    EnclosureChecks (Reduction.decodedData s w.val reps D count B) (Reduction.instanceData s w.val)
      (ReductionAdjoint.numbers s.base (Reduction.root s w.val) N)
      (ReductionAdjoint.reduction s.base (Reduction.root s w.val) B) :=
  enclosureChecks_of_witness ProfileField.givenJets_model_valid witness_exactModes
    witness_differentiableKeys ProfileField.agreesWithPaper_of_witness witness_velocitySymmetries
    s reps k w D count N B

attribute [local irreducible] withSecantCertificate Reduction.decodedData Reduction.instanceData
  ReductionAdjoint.numbers ReductionAdjoint.reduction

/-- Validity of the one packed certificate supplies all four decoded records
with their cumulative checks. -/
theorem exists_enclosureChecks_checked
    (s : Reduction.Layout n width c e m) (reps : Finset Label) (k : SecantLayout)
    (D : CellLayerData (Parameters s) (Fin c) e m) (count : D.mesh.count = n)
    (N : CoerciveNumbers) (B : ReductionEntries (Parameters s))
    (valid : (withSecantCertificate s (sharedPrograms s) reps k).Valid) :
    ∃ (w : (withSecantCertificate s (sharedPrograms s) reps k).witness)
      (d : CellLayerData (Parameters s) (Fin c) e m)
      (X : Instance.InstanceData (Parameters s) (Fin c) e m)
      (ν : CoerciveNumbers) (b : ReductionEntries (Parameters s)),
      d = Reduction.decodedData s w.val reps D count B ∧ X = Reduction.instanceData s w.val ∧
      ν = ReductionAdjoint.numbers s.base (Reduction.root s w.val) N ∧
      b = ReductionAdjoint.reduction s.base (Reduction.root s w.val) B ∧
      EnclosureChecks d X ν b := by
  obtain ⟨data, pass⟩ := valid
  let w : (withSecantCertificate s (sharedPrograms s) reps k).witness := ⟨data, pass⟩
  have checks := enclosureChecks_checked s reps k w D count N B
  exact ⟨w, Reduction.decodedData s w.val reps D count B, Reduction.instanceData s w.val,
    ReductionAdjoint.numbers s.base (Reduction.root s w.val) N,
    ReductionAdjoint.reduction s.base (Reduction.root s w.val) B,
    rfl, rfl, rfl, rfl, checks⟩

/-- info: 'AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative.enclosureChecks_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms enclosureChecks_checked

/-- info: 'AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative.exists_enclosureChecks_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_enclosureChecks_checked

end AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
