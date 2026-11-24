import Translation.OffsetEnclosureCheckedPrograms
import Translation.OffsetEnclosureQuadratic

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
noncomputable section

def paperCoefficient (D : CellLayerData k C nE nM) (R : ProfileShapeEntry k)
    (Pr : PressureShapeEntry k) (O : OffsetExpansionEntry k) : Coefficient k → ℝ → Space → Space
  | .centre => O.centreCoefficient D R Pr
  | .linear i => O.linearCoefficient D R Pr i
  | .quadratic i l => O.quadraticCoefficient R i l

end
end AlpogeBuckmaster.Translation.OffsetEnclosure

namespace AlpogeBuckmaster.Translation.ReductionOffset
open NumericalCertificates RealNode Breakdown
open Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open MeasureTheory OffsetEnclosure
noncomputable section

private theorem centre_mem (k : ℕ) : Coefficient.centre ∈ coefficientRows k := by simp [coefficientRows]

private theorem linear_mem (i : Fin k) : Coefficient.linear i ∈ coefficientRows k := by
  have h : Coefficient.linear i ∈ (List.finRange k).map Coefficient.linear := List.mem_map.mpr
    ⟨i, List.mem_finRange i, rfl⟩
  simp [coefficientRows, h]

private theorem quadratic_mem (i l : Fin k) (h : i ≤ l) : Coefficient.quadratic i l ∈ coefficientRows k := by
  unfold coefficientRows
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr
    ⟨l, List.mem_filter.mpr ⟨List.mem_finRange l, decide_eq_true h⟩, rfl⟩⟩

private theorem swap_subtraction (a b c : ℝ) : a - (b - c) = c - (b - a) := by ring

set_option maxHeartbeats 1800000 in
/-- The finite pairing and tail programs imply the paper offset condition.
The supplied paper fields are the projections of the common reduction data. -/
theorem offsetExpansion_of_program_agreement (s : ReductionAdjoint.Layout n) (m : ℕ) (w : (checkedPrograms s m).witness)
    (D : CellLayerData (count s) C nE nM) (O₀ : OffsetExpansionEntry (count s))
    (agree : Agrees) :
    let c := s.base.base
    let packed := extensionData c m (reductionView s) w.val
    let b := OffsetEnclosure.baseData c m packed
    let R := profile c b
    let Pr := InstantiationCandidate.decodePressure c (ReductionCandidate.core c b)
    let Z := adjoints c b
    let O := linkedOffset c b (withPackedOffset c m packed O₀)
    (∀ j ∈ D.cert.adjointSet, (shiftLayout c).adjoint j = true) →
    (∀ i j, D.cert.frame i j = sampledFrame c b (pairCoord i j)) →
    D.cert.params = defectDomain c b →
    (∀ a t, ∀ᵐ y : Space ∂volume,
      coefficientAt c b (coefficientProgram c a) t y = paperCoefficient D R Pr O a t y) →
    (∀ q t, ∀ᵐ y : Space ∂volume,
      defectAt c b (defectProgram c) q t y = (Offset.withOffsetData D.cert O).defect q t y) →
    IsOffsetExpansionEntry {D with cert := Offset.withOffsetData D.cert O} R Pr Z O := by
  intro c packed b R Pr Z O active frame dom coeffEq defectEq
  let fields := coefficientProgram c
  let defect := defectProgram c
  let pairs := pairWitness s m fields defect w
  let base := withoutPairs c m fields pairs
  have selection : base.val = packed := pairWitness_data s m fields defect w
  have identity : OffsetEnclosure.baseData c m base.val = b := congrArg (OffsetEnclosure.baseData c m) selection
  have positive := radius_positive c m base
  rw [identity] at positive
  have pair (j : Fin (count s)) (hj : j ∈ D.cert.adjointSet) (a : Coefficient (count s))
      (ha : a ∈ coefficientRows (count s)) :
      |ballPairing R.matchRadius (paperCoefficient D R Pr O a) (sampledAdjoint c b j) -
        (frameTerm c b j a - pairingValue c m packed j a 0)| ≤ pairingValue c m packed j a 1 := by
    have raw := checkedPairing s m w j a (active j hj) ha agree
    have data : (pairWitness s m fields defect w).val = packed := selection
    change PairingChecks m _ _ _ _ _ at raw
    erw [data] at raw
    apply pairing_bound_of_evaluator raw positive.le
    refine Filter.Eventually.of_forall fun t => ae_restrict_of_ae ?_
    exact (coeffEq a t).mono (fun y h => congrArg (fun x => inner ℝ x (sampledAdjoint c b j t y)) h.symm)
  have tail := checkedTail s m w
  have defectData : (defectWitness s m fields defect w).val = packed := defectWitness_data s m fields defect w
  change TailChecks _ _ _ _ at tail
  erw [defectData] at tail
  have farAdj (j : Fin (count s)) (hj : j ∈ D.cert.adjointSet) :=
    farAdjoint_of_witness c m base j (active j hj) agree
  apply Offset.offset_expansion_of_pairing_bounds D R Pr Z O
  · intro j hj
    have h := pair j hj .centre (centre_mem _)
    change |O.offsetCentre j - ((∑ l, D.cert.frame l j * O.multCentre l) -
       ballPairing R.matchRadius (O.centreCoefficient D R Pr) (sampledAdjoint c b j))| ≤ O.centreErr j
    simp only [paperCoefficient, frameTerm, ← frame] at h
    rw [swap_subtraction]
    exact h
  · intro j hj i
    have h := pair j hj (.linear i) (linear_mem i)
    change |O.offsetLinear j i - ((∑ l, D.cert.frame l j * O.multTangent i l) -
       ballPairing R.matchRadius (O.linearCoefficient D R Pr i) (sampledAdjoint c b j))| ≤ O.linearErr j i
    simp only [paperCoefficient, frameTerm, ← frame] at h
    rw [swap_subtraction]
    exact h
  · intro j hj i l hil
    have h := pair j hj (.quadratic i l) (quadratic_mem i l hil)
    change |O.offsetQuad j i l + ballPairing R.matchRadius (O.quadraticCoefficient R i l)
      (sampledAdjoint c b j)| ≤ O.quadErr j i l
    rw [add_comm]
    simp only [paperCoefficient, frameTerm, zero_sub, sub_neg_eq_add] at h
    exact h
  · exact tail.bound_nonneg
  · intro j hj
    have h := (farAdj j hj).1
    rwa [selection] at h
  · intro q hq
    apply tail.exterior_energy_of_ae positive (dom ▸ hq)
    refine Filter.Eventually.of_forall fun t => ae_restrict_of_ae ?_
    exact (defectEq q t).mono (fun _ h => congrArg norm h.symm)
  · intro j hj
    have h := (farAdj j hj).2
    rwa [identity, selection] at h

end
end AlpogeBuckmaster.Translation.ReductionOffset
