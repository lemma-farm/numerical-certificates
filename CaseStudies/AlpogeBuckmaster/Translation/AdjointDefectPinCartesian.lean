import Translation.AdjointDefectCylSecants
import Translation.PinCartesian

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode Breakdown Breakdown.AdjointDefect MeasureTheory
noncomputable section

set_option maxHeartbeats 1200000

attribute [local irreducible] PinCartesian.matrix pointLipschitz pointSecantMargin

/-- Point queries compare the decoded cell-polynomial matrix with four
samples of the same cylindrical pin potential installed in the row. -/
theorem pin_round_of_cell_checks (s : PotentialEntry.Layout P n k)
    (w : (PotentialEntry.certificate s).witness) (m : ℕ)
    (d : ExtendedCertificateData k) (r : AdjointDefectEntry k)
    (pin : d.pin = (PotentialEntry.decodePinShape s w.val m).pinField)
    (L : Fin k → NNReal) (cap : Fin k → ℝ → Space → ℝ)
    (energy : EnergyChecks w.val shells (Set.univ : Set (Fin k → ℝ))
      (fun _ σ y => ∑ l, cap l σ y) r.pinRound)
    (lipPass : ∀ l σ x y ε, 0 < ε → 0 <
      ((pointLipschitz (PotentialEvaluation.cylindricalField (PotentialEntry.cylindrical s l) m)).eval
        (pairArgs w.val σ x y (L l) ε)).get .here (fun i => Fin.elim0 i))
    (secantPass : ∀ l σ y, ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0, 0 <
      ((pointSecantMargin (PotentialEvaluation.cylindricalField (PotentialEntry.cylindrical s l) m)
        (PinCartesian.matrix s l m)).eval
        (marginArgs w.val σ y h (cap l σ y) ε)).get .here (fun i => Fin.elim0 i)) :
    let r' := {r with pins := (PotentialEntry.decodePinShape s w.val m).pinData}
    ∀ c : Fin k → ℝ,
      periodLIntegral (fun σ y => matSq (∑ l, c l • (d.pin l σ y - fderiv ℝ (r'.pins.potential l σ) y))) ≤
        ENNReal.ofReal (r'.pinRound ^ 2 * ∑ l, c l ^ 2) := by
  refine pin_round_of_packed_checks s w m d r (fun l => PinCartesian.matrix s l m) ?_ L cap energy lipPass secantPass
  intro l σ y
  rw [pin]
  exact PinCartesian.matrix_eval s w.val l m σ y

/-- There is no independent pin energy function to validate. The common
radial sample sets the sum of the per-pin budgets directly. -/
theorem pin_round_of_radial_checks (s : PotentialEntry.Layout P n k)
    (w : (PotentialEntry.certificate s).witness) (m : ℕ)
    (d : ExtendedCertificateData k) (r : AdjointDefectEntry k)
    (pin : d.pin = (PotentialEntry.decodePinShape s w.val m).pinField)
    (L : Fin k → NNReal) (layout : EnergyLayout P shells k)
    (v : (energyCertificate layout).witness) (same : v.val = w.val)
    (capEq : cap layout w.val = r.pinRound)
    (origin : vectorEntry (read layout.knots w.val) 0 = 0)
    (ordered : ∀ i < shells+1, vectorEntry (read layout.knots w.val) i <
      vectorEntry (read layout.knots w.val) (i+1))
    (lipPass : ∀ l σ x y ε, 0 < ε → 0 <
      ((pointLipschitz (PotentialEvaluation.cylindricalField (PotentialEntry.cylindrical s l) m)).eval
        (pairArgs w.val σ x y (L l) ε)).get .here (fun i => Fin.elim0 i))
    (secantPass : ∀ l σ y, ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0, 0 <
      ((pointSecantMargin (PotentialEvaluation.cylindricalField (PotentialEntry.cylindrical s l) m)
        (PinCartesian.matrix s l m)).eval
        (marginArgs w.val σ y h (‖sampleVector layout w.val (fun _ => 0) σ y‖^2 / k) ε)).get
        .here (fun i => Fin.elim0 i)) :
    let r' := {r with pins := (PotentialEntry.decodePinShape s w.val m).pinData}
    ∀ c : Fin k → ℝ,
      periodLIntegral (fun σ y => matSq (∑ l, c l • (d.pin l σ y - fderiv ℝ (r'.pins.potential l σ) y))) ≤
        ENNReal.ofReal (r'.pinRound ^ 2 * ∑ l, c l ^ 2) := by
  intro r'
  let B (σ : ℝ) (y : Space) := ‖sampleVector layout w.val (fun _ => 0) σ y‖^2
  have density : ∀ σ y, (∑ _l : Fin k, B σ y / k) ≤ B σ y := by
    intro σ y
    by_cases h : k = 0
    · simp [h, B]
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr h)]
  have energy := period_energy layout v (fun _ => 0) (fun σ y => ∑ _l : Fin k, B σ y / k)
    (by simpa only [same] using origin) (by simpa only [same] using ordered)
    (by rw [same]; exact fun σ _ y => density σ y)
  rw [same, capEq] at energy
  refine pin_round_of_packed_bound s w m d r (fun l => PinCartesian.matrix s l m) ?_ L
    (fun _ σ y => B σ y / k) energy lipPass secantPass
  intro l σ y
  rw [pin]
  exact PinCartesian.matrix_eval s w.val l m σ y


end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
