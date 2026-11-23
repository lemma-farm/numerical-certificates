import Translation.PairSurrogateBudget

namespace AlpogeBuckmaster.Translation.PairSurrogate

open NumericalCertificates Breakdown Breakdown.CertCell AssemblyGamma
open Breakdown.CellCert.CellAnalysis Breakdown.CoerciveWeak
open MeasureTheory
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

abbrev PinExact (D : CellLayerData k C nE nM) (R : CellCalculus.CellCalculusEntry D) : Prop :=
  ∀ K i ι, ∀ p ∈ (D.mesh.box K).rect, ∀ a b,
    R.pairProfile K (.inr i) ι p a b = CellCalculus.gradAt D.azimuthOrder ι (D.cert.pin i) a b p

/-- Only actuator profiles need a polynomial representation in this test.
Pins can be decoded separately by their exact closed-cell Fourier formula. -/
structure ActuatorProfilesMatch (P : Profiles D degree) (R : CellCalculus.CellCalculusEntry D) : Prop where
  labels : P.labels = R.pairLabels
  profiles : ∀ K, ∀ ι ∈ P.labels, ∀ i p a b, P.decode K (.inl i) ι p a b = R.pairProfile K (.inl i) ι p a b

theorem ActuatorProfilesMatch.of_profiles {P : Profiles D degree} (h : P.Matches R) :
    ActuatorProfilesMatch P R :=
  ⟨h.labels, fun K ι hι i => h.profiles K ι hι (.inl i)⟩

/-- The supports are tested on finite sets read from the actual actuator and pin data. -/
structure SupportChecks (S : Fin k → Finset Label) (R : CellCalculus.CellCalculusEntry D) : Prop where
  actuator : ∀ i, ∀ ι ∈ S i, ι ∈ R.pairLabels ∧ -ι ∈ R.pairLabels
  pin : ∀ i K, ∀ ι ∈ (D.pinValues i).labels K, ι ∈ R.pairLabels ∧ -ι ∈ R.pairLabels

/-- Both secant tests use the same true velocity-mode evaluator and pairing
profiles. The zero envelope is used only off the selected slack labels. -/
structure Checks (s : Sampler D) (P : Profiles D degree) (B : ErrorTables R errorDegree)
    (S : Fin k → Finset Label) (radius : Fin D.mesh.count → ℝ)
    (curvature : Fin D.mesh.count → Fin k → Label → ℝ) (e : ℝ) : Prop where
  support : SupportChecks S R
  radius_pos : ∀ K, 0 < radius K
  exactOff : ∀ K i, ∀ ι ∈ R.pairLabels, ι ∉ R.pairSlackLabels K →
    SecantChecks s P K i ι 0 (radius K) (curvature K i ι)
  slack : ∀ K i (ι : R.pairSlackLabels K),
    SecantChecks s P K i ι.1 (B.polynomial K ι i) (radius K) (curvature K i ι.1)
  budget : B.BudgetChecks e

theorem pairSurrogate_of_checks {F : GivenShape.GivenShapeEntry k}
    (act : ActuatorModes D F) (s : Sampler D) (P : Profiles D degree)
    (B : ErrorTables R errorDegree) (S : Fin k → Finset Label)
    (radius : Fin D.mesh.count → ℝ) (curvature : Fin D.mesh.count → Fin k → Label → ℝ)
    {e : ℝ} (mesh : IsCellMesh D.mesh) (cell : CellCalculus.CellCalculusConditions D R)
    (profile : ActuatorProfilesMatch P R) (pin : PinExact D R)
    (slack_in : ∀ K, R.pairSlackLabels K ⊆ R.pairLabels)
    (slack_pos : ∀ K, ∀ ι ∈ R.pairSlackLabels K, 0 < R.pairSlackWeight K ι)
    (check : Checks s P B S radius curvature e) :
    InstancePair.IsPairSurrogate D R S B.errorCap := by
  refine ⟨check.support.actuator, check.support.pin, pin, ?_, ?_, slack_in, slack_pos, ?_⟩
  · intro K i ι hi off p hp a b
    have hP : ι ∈ P.labels := by simpa only [profile.labels] using hi
    have h := (check.exactOff K i ι hi off).bounds act s P K i ι 0 (check.radius_pos K) p hp
    have hzero : Real.sqrt (cnormSq (difference P K i ι p)) ≤ 0 := by
      change Real.sqrt (cnormSq (fun c : Grad =>
        CellCalculus.gradAt D.azimuthOrder ι (gradField (D.cert.actuator i)) c.1 c.2 p -
          P.decode K (.inl i) ι p c.1 c.2)) ≤ 0
      simpa only [map_zero, norm_zero] using h
    rw [← profile.profiles K ι hP i p a b]
    exact exact_of_zero_envelope P K i ι p (a,b) hzero
  · intro K g ι a b
    rcases cell.pair_profile_regular K g ι with ⟨meas, C, bound⟩
    exact ⟨meas a b, C, fun p hp => bound p hp a b⟩
  · intro K
    let cost (ι : Label) := (4 * R.pairSlackWeight K ι)⁻¹ * ∑ i : Fin k,
      ∫ p in (D.mesh.box K).rect, p.1 * ∑ a : Fin 3, ∑ b : Fin 3,
        ‖R.pairProfile K (.inl i) ι p a b -
          CellCalculus.gradAt D.azimuthOrder ι (gradField (D.cert.actuator i)) a b p‖ ^ 2
    change (∑ ι ∈ R.pairSlackLabels K, cost ι) ≤ B.errorCap K
    calc
      _ = ∑ ι : R.pairSlackLabels K, cost ι.1 := (Finset.sum_attach _ cost).symm
      _ ≤ B.charge K := by
        unfold ErrorTables.charge
        apply Finset.sum_le_sum
        intro ι _
        unfold cost
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (mul_nonneg (by norm_num) (slack_pos K ι.1 ι.2).le))
        apply Finset.sum_le_sum
        intro i _
        have hl : ι.1 ∈ P.labels := by
          rw [profile.labels]
          exact slack_in K ι.2
        simp_rw [← profile.profiles K ι.1 hl i]
        apply error_integral_le act P K (mesh.box_valid K) i ι.1
        exact (check.slack K i ι).bounds act s P K i ι.1 (B.polynomial K ι i) (check.radius_pos K)
      _ ≤ _ := B.charge_le check.budget K

/-- The surrogate and the combined cell budget furnish the same witness used
by the paper's cell hypothesis. -/
theorem pairSurrogateBudget_of_checks {F : GivenShape.GivenShapeEntry k}
    (act : ActuatorModes D F) (s : Sampler D) (P : Profiles D degree)
    (B : ErrorTables R errorDegree) (S : Fin k → Finset Label)
    (radius : Fin D.mesh.count → ℝ) (curvature : Fin D.mesh.count → Fin k → Label → ℝ)
    {e : ℝ} (mesh : IsCellMesh D.mesh) (cell : CellCalculus.CellCalculusConditions D R)
    (profile : ActuatorProfilesMatch P R) (pin : PinExact D R)
    (slack_in : ∀ K, R.pairSlackLabels K ⊆ R.pairLabels)
    (slack_pos : ∀ K, ∀ ι ∈ R.pairSlackLabels K, 0 < R.pairSlackWeight K ι)
    (check : Checks s P B S radius curvature e) :
    ∃ ePair : Fin D.mesh.count → ℝ, InstancePair.IsPairSurrogate D R S ePair ∧
      (∑ K, R.kappaCost K) + ∑ K, ePair K ≤ e :=
  ⟨B.errorCap, pairSurrogate_of_checks act s P B S radius curvature mesh cell profile pin
    slack_in slack_pos check, B.total_le check.budget⟩

end
end AlpogeBuckmaster.Translation.PairSurrogate
