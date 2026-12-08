import Translation.ReductionCandidateData
import Translation.ReferenceInstantiation

namespace AlpogeBuckmaster.Translation.ReductionCandidate
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation Breakdown.CellLayerSystem
open InstantiationCandidate (Layout)
noncomputable section

theorem partialChecks_of_witness
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n)
    (X : Instance.InstanceData (parameters s) C nE nM) (N : CoerciveNumbers) (B : ReductionEntries (parameters s)) :
    PartialChecks (decodedData s w.val reps D count B) (ReferenceInstantiation.instanceData s (reference s w.val) X)
      (numbers s w.val N) (reduction s w.val B) := by
  let v : (ReferenceInstantiation.certificate s).witness :=
    ⟨reference s w.val,(AppendBlock.baseWitness _ (AdjointLinks.coefficientBlock (parameters s)) w).property⟩
  let b := core s w.val
  let d := ReferenceInstantiation.decodedData s v.val reps D count
  let f := ReferenceInstantiation.shape s v.val
  let c := links s w.val
  let o := (reduction s w.val B).offset
  obtain ⟨givenShape,h⟩ :=
    ReferenceInstantiation.referenceInstantiation_of_witness regularity agree s v reps D count X N
  have period : (AdjointLinks.withLinksData d c o).cert.period = d.cert.period :=
    (funext (AdjointLinks.period_withAffine s.base.base.rowShift.shift (LinkedInstantiation.freqTable s b)
      c B.offset d)).trans (LinkedInstantiation.base_period s b reps
        {D with givenHess := knotZeroHess f.params f.model} count f).symm
  have kept := LinkedInstantiation.keep_facts s b d f N _ c o h period
  exact ⟨kept.azimuth,given_withLinks _ _ _ _ givenShape,kept.shape_valueSets,kept.coerciveL2_ge,
    kept.coercivePin_ge,kept.instantiation,kept.shift_numbers,AdjointLinks.links_of_data d _ _ c o _,
    kept.constants,kept.rows⟩

/-- Existential soundness for the decoded records and the six translated
outer checks. Validity supplies the only numerical candidate in the proof. -/
theorem exists_partialChecks_of_valid
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (s : Layout n) (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) C nE nM)
    (count : D.mesh.count = n) (X : Instance.InstanceData (parameters s) C nE nM)
    (N : CoerciveNumbers) (B : ReductionEntries (parameters s)) (valid : (certificate s).Valid) :
    ∃ (d : CellLayerData (parameters s) C nE nM) (x : Instance.InstanceData (parameters s) C nE nM)
      (ν : CoerciveNumbers) (b : ReductionEntries (parameters s)), PartialChecks d x ν b := by
  obtain ⟨data,passes⟩ := valid
  exact ⟨_,_,_,_,partialChecks_of_witness regularity agree s ⟨data,passes⟩ reps D count X N B⟩

end
end AlpogeBuckmaster.Translation.ReductionCandidate
