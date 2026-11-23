import Auxiliary.NontrivialityChecks
import Auxiliary.NontrivialityIntegral
import Translation.ShiftDomain
import Translation.CertificateScalarsData

namespace AlpogeBuckmaster.Translation.Nontriviality
open NumericalCertificates RealNode ShiftEnclosure Breakdown Breakdown.CertCell
open MeasureTheory Set
noncomputable section

attribute [local irreducible] ShiftEnclosure.certificate CertificateScalars.certificate
  CertificateScalars.shiftWitness familyAt projectSeed upper lower lowerDomain budgets

private theorem axis_displacement {step t : ℝ} (hs : 0 < step) (ht : |t| ≤ step) :
    let seed : Space := (t / step) • unitVector 0
    displacement step (seed 0 • unitVector 0) = t • unitVector 0 := by
  intro seed
  have h0 : seed 0 = t / step := by simp [seed, unitVector]
  have hn : ‖(t / step) • unitVector 0‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, show ‖unitVector 0‖ = 1 by simp [unitVector], mul_one,
      abs_div, abs_of_pos hs]
    exact (div_le_one hs).2 ht
  rw [h0, displacement, max_eq_left hn, div_one, smul_smul]
  rw [mul_comm step (t / step), div_mul_cancel₀ t hs.ne']

set_option maxHeartbeats 1000000 in
/-- The lower and upper tests sample the decoded profile on the same
parameter set used by the paper. The upper cap also ensures the Jacobian
integral has finite mass, as required to take its real value. -/
theorem nontrivial_of_checks (s : Layout) (w : (ShiftEnclosure.certificate s).witness)
    (b : Tensor Bounds) (pass : Passes s b w.val) (d : ExtendedCertificateData s.chart.parameters)
    (params : d.params ⊆ (withParameters s w.val d).params)
    (field : ∀ q ∈ d.params, d.profile q = familyAt s w.val q)
    (weight : d.weight = packedEntry w.val 0 ScalarField.weight.column)
    (size : d.sizeBound = packedEntry w.val 0 ScalarField.sizeBound.column) :
    ∀ q ∈ d.params, 4 * d.sizeBound ^ 2 / d.weight <
      (periodLIntegral (fun σ y => matSq (fderiv ℝ (d.profile q σ) y))).toReal := by
  intro q hq
  let step := packedEntry w.val 0 (offStep s)
  have hstep : 0 < step := (mesh_geometry s w.val (mesh_of_witness s w.val w.property)).1
  have oq : q ∈ Set.range (fun (z : Fin s.chart.parameters → ℝ) i =>
      project s w.val (fun u => z (u 0)) (vecCoord i)) := by
    rw [range_projectSeed s w]
    exact params hq
  obtain ⟨z', hz⟩ := oq
  let z : Tensor (Vec s.chart.parameters) := fun u => z' (u 0)
  have hz' : project s w.val z = fun u => q (u 0) := by
    funext u
    have eta : vecCoord (u 0) = u := by
      funext i
      exact Fin.cases rfl (fun j => Fin.elim0 j) i
    exact (congrArg (project s w.val z) eta).symm.trans (congrFun hz (u 0))
  have budget (ε : ℝ) (he : 0 < ε) :=
    (budgets_eval s b w.val ε 0 z 0 0).1 (pass ε he z 0 0 0).1
  obtain ⟨hr, _, _, hab, hl, hu, cmp⟩ := budget 1 zero_lt_one
  have ha : 0 ≤ entry b 4 := (nonnegative_iff_positive_slack _).2 fun ε he => (budget ε he).2.1
  have hb : entry b 5 ≤ 1 := sub_nonneg.mp <|
    (nonnegative_iff_positive_slack _).2 fun ε he => (budget ε he).2.2.1
  rw [weight, size, field q hq]
  refine cmp.trans_le (period_lower (familyAt s w.val q) (centre b) hstep hu.le hl.le hr ha hb
    (sub_pos.mp hab) ?_ ?_)
  · intro σ y h hh
    obtain ⟨seed, hseed⟩ : h ∈ Set.range (displacement step) := by
      rw [range_displacement hstep, Metric.mem_closedBall, dist_zero_right]
      exact hh
    apply sub_nonneg.mp
    apply (nonnegative_iff_positive_slack _).2
    intro ε he
    have raw : Positive (n := 1) ((upper s).eval (args s b w.val ε z σ y seed)) :=
      (pass ε he z σ y seed).2.1
    have check := (upper_eval s b w.val ε σ z y seed q hz').mp raw
    change displacement (packedEntry w.val 0 (offStep s)) seed = h at hseed
    rw [hseed] at check
    exact check
  · intro σ hσ y hy t ht
    let seed : Space := (t / step) • unitVector 0
    have hseed : displacement step (seed 0 • unitVector 0) = t • unitVector 0 :=
      axis_displacement hstep ht
    have hnorm : ‖t • unitVector 0‖ = |t| := by simp [norm_smul, unitVector, Real.norm_eq_abs]
    have inside : 0 < entry b 3 ^ 2 - ‖y-centre b‖^2 := by
      have hy' : ‖y-centre b‖ < entry b 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      exact sub_pos.mpr (pow_lt_pow_left₀ hy' (norm_nonneg _) (by decide))
    apply sub_nonneg.mp
    apply (nonnegative_iff_positive_slack _).2
    intro ε he
    have domain := (lowerDomain_eval s b w.val ε σ z y seed).2
      ⟨inside, sub_pos.mpr hσ.1, sub_pos.mpr hσ.2⟩
    have raw : Positive (n := 1) ((lower s).eval (args s b w.val ε z σ y seed)) :=
      (pass ε he z σ y seed).2.2 domain
    have check := (lower_eval s b w.val ε σ z y seed q hz').mp raw
    change displacement (packedEntry w.val 0 (offStep s)) (seed 0 • unitVector 0) = _ at hseed
    rwa [hseed, hnorm] at check


set_option maxHeartbeats 1000000 in
/-- The scalar candidate supplies all four links to the same shift witness by
its decoder. The new bounds remain in the supplemental test block. -/
theorem nontrivial_decoded (s : RowActuators.Layout n)
    (w : (CertificateScalars.certificate s).witness) (b : Tensor Bounds)
    (pass : Passes s.rowShift.shift b (CertificateScalars.shiftTable s w.val))
    (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM)
    (count : D.mesh.count = n)
    (F : GivenShape.GivenShapeEntry s.rowShift.shift.chart.parameters) :
    let d := (CertificateScalars.decodedData s w.val reps D count F).cert
    ∀ q ∈ d.params, 4 * d.sizeBound ^ 2 / d.weight <
      (periodLIntegral (fun σ y => matSq (fderiv ℝ (d.profile q σ) y))).toReal := by
  intro d
  let shift := CertificateScalars.shiftWitness s w
  have same : shift.val = CertificateScalars.shiftTable s w.val :=
    CertificateScalars.shiftWitness_value s w
  have passes : Passes s.rowShift.shift b shift.val := by rw [same]; exact pass
  apply nontrivial_of_checks s.rowShift.shift shift b passes d
  · rw [same]
    exact fun _ h => h
  · rw [same]
    exact fun _ _ => rfl
  · rw [same]
    rfl
  · rw [same]
    rfl

end
end AlpogeBuckmaster.Translation.Nontriviality
