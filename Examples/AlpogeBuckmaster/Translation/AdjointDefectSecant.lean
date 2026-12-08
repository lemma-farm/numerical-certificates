import Certificate.AdjointDefectSecant
import Translation.AdjointDefectDensity
import Auxiliary.AdjointDefectSecantLimit

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure
open NumericalCertificates RealNode Breakdown Breakdown.AdjointDefect MeasureTheory Filter
open scoped Topology
noncomputable section

set_option maxHeartbeats 800000

def secantArgs (G : Space →L[ℝ] Space) (F : Space → Space) (y : Space) (h cap ε : ℝ) :
    Tuple Tensor [Mat 3 3,Mat 3 3,R0,R0] :=
  .cons (matrixTensor G) (.cons (fun u => secant F y h (u 1) (u 0))
    (.cons (fun _ => cap) (.cons (fun _ => ε) .nil)))

private def gate (i j : Fin n) : ℝ := ((if (i.val : ℤ)-j.val=0 then 1 else 0 : ℤ) : ℝ)
private theorem gate_eq (i j : Fin n) : gate i j = if i=j then 1 else 0 := by
  simp [gate,sub_eq_zero,Fin.ext_iff.symm, apply_ite]

private theorem secantDifference_eval (g d : Slot Γ (Mat 3 3)) (env : Tuple Tensor Γ) (o : Coord []) :
    (secantDifference g d).eval env o =
      ∑ a : Fin 3, ∑ b : Fin 3, (env.get g (pairCoord a b)-env.get d (pairCoord a b))^2 := by
  change (∑ u : Coord [3,3], ∑ v : Coord [3,3], (env.get g u-env.get d v)^2 *
    gate (u 0) (v 0) * gate (u 1) (v 1)) = _
  simp_rw [sumMatrix]
  change (∑ a : Fin 3, ∑ b : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    (env.get g (pairCoord a b)-env.get d (pairCoord j k))^2 * gate a j * gate b k) = _
  simp [gate_eq,mul_ite]

theorem secantMargin_eval (G : Space →L[ℝ] Space) (F : Space → Space) (y : Space) (h cap ε : ℝ)
    (o : Coord []) :
    (secantMargin.eval (secantArgs G F y h cap ε)).get .here o =
      cap - (∑ b, ‖G (unitVector b)-secant F y h b‖^2) + ε := by
  let Γ := [Mat 3 3,Mat 3 3,R0,R0]
  let env := secantArgs G F y h cap ε
  let g : Slot Γ (Mat 3 3) := .here
  let d : Slot Γ (Mat 3 3) := .next .here
  let density := (secantDifference g d).eval env
  change (∑ u : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (cap-density u+ε)) = _
  have hD (u : Coord []) : density u = ∑ b, ‖G (unitVector b)-secant F y h b‖^2 := by
    rw [show density u = _ from secantDifference_eval g d env u, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  simp [Coord,hD]

attribute [local irreducible] secantMargin

/-- The finite secant margins control the actual derivative error, including
at points with a zero derivative under Mathlib's totalized definition. -/
theorem matSq_fderiv_sub_le_of_secants (G : Space →L[ℝ] Space) (F : Space → Space)
    (y : Space) (cap : ℝ)
    (pass : ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0, 0 < (secantMargin.eval (secantArgs G F y h cap ε)).get
      .here (fun i => Fin.elim0 i))
    (baseline : ¬ DifferentiableAt ℝ F y → matSq G ≤ cap) :
    matSq (G-fderiv ℝ F y) ≤ cap := by
  apply matSq_fderiv_sub_le_of_secant_norms G F y cap _ baseline
  intro h hh
  apply sub_nonneg.mp
  apply (nonnegative_iff_positive_slack _).2
  intro ε he
  simpa only [secantMargin_eval] using pass h hh ε he

/-- The zero prediction is the gradient-energy test for a potential. Its
secant margins supply the nonnegative cap also at nondifferentiable points. -/
theorem matSq_fderiv_le_of_secants (F : Space → Space) (y : Space) (cap : ℝ)
    (pass : ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0, 0 < (secantMargin.eval (secantArgs 0 F y h cap ε)).get
      .here (fun i => Fin.elim0 i)) :
    matSq (fderiv ℝ F y) ≤ cap := by
  have cap_nonneg : 0 ≤ cap := by
    have hs : 0 ≤ cap - (∑ b, ‖(0 : Space →L[ℝ] Space) (unitVector b) - secant F y (1/2) b‖^2) :=
      (nonnegative_iff_positive_slack _).2 fun ε he => by
        simpa only [secantMargin_eval] using pass (1/2) (by norm_num) ε he
    exact (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (sub_nonneg.mp hs)
  have bound := matSq_fderiv_sub_le_of_secants 0 F y cap pass (fun _ => by
    simpa [matSq] using cap_nonneg)
  simpa [matSq, zero_sub] using bound

/-- A radial envelope for the secant energy caps gives the paper's actual
pin roundoff bound. Each zero-derivative fallback can also be checked on the
raw pin entries. -/
theorem pin_round_of_secant_energy {v : Tensor P} (d : ExtendedCertificateData k) (r : AdjointDefectEntry k)
    (cap : Fin k → ℝ → Space → ℝ)
    (energy : EnergyChecks v m (Set.univ : Set (Fin k → ℝ)) (fun _ σ y => ∑ l, cap l σ y) r.pinRound)
    (pass : ∀ l σ y, ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0,
      0 < (secantMargin.eval (secantArgs (d.pin l σ y) (r.pins.potential l σ) y h (cap l σ y) ε)).get
        .here (fun i => Fin.elim0 i))
    (baseline : ∀ l σ y, ¬ DifferentiableAt ℝ (r.pins.potential l σ) y → matSq (d.pin l σ y) ≤ cap l σ y) :
    ∀ c : Fin k → ℝ,
      periodLIntegral (fun σ y => matSq (∑ l, c l • (d.pin l σ y - fderiv ℝ (r.pins.potential l σ) y))) ≤
        ENNReal.ofReal (r.pinRound ^ 2 * ∑ l, c l ^ 2) := by
  apply pin_round_of_energy d r
  refine le_trans ?_ energy.bound_const
  unfold periodLIntegral
  exact lintegral_mono fun σ => lintegral_mono fun y => ENNReal.ofReal_le_ofReal <|
    Finset.sum_le_sum fun l _ => matSq_fderiv_sub_le_of_secants _ _ _ _ (pass l σ y) (baseline l σ y)

/-- A checked Lipschitz bound removes the pointwise fallback from the
integrated pin roundoff condition. The derivative exists almost everywhere. -/
theorem pin_round_of_lipschitz_secant_bound (d : ExtendedCertificateData k)
    (r : AdjointDefectEntry k) (cap : Fin k → ℝ → Space → ℝ) (L : Fin k → NNReal)
    (lipschitz : ∀ l σ, LipschitzWith (L l) (r.pins.potential l σ))
    (energy : periodLIntegral (fun σ y => ∑ l, cap l σ y) ≤ ENNReal.ofReal (r.pinRound ^ 2))
    (pass : ∀ l σ y, ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0,
      0 < (secantMargin.eval (secantArgs (d.pin l σ y) (r.pins.potential l σ) y h (cap l σ y) ε)).get
        .here (fun i => Fin.elim0 i)) :
    ∀ c : Fin k → ℝ,
      periodLIntegral (fun σ y => matSq (∑ l, c l • (d.pin l σ y - fderiv ℝ (r.pins.potential l σ) y))) ≤
        ENNReal.ofReal (r.pinRound ^ 2 * ∑ l, c l ^ 2) := by
  apply pin_round_of_energy d r
  refine le_trans ?_ energy
  unfold periodLIntegral
  refine lintegral_mono fun σ => lintegral_mono_ae ?_
  have h : ∀ᵐ y : Space ∂volume, ∀ l, DifferentiableAt ℝ (r.pins.potential l σ) y :=
    ae_all_iff.2 fun l => (lipschitz l σ).ae_differentiableAt
  filter_upwards [h] with y hy
  apply ENNReal.ofReal_le_ofReal
  exact Finset.sum_le_sum fun l _ => matSq_fderiv_sub_le_of_secants _ _ _ _ (pass l σ y)
    (fun contra => (contra (hy l)).elim)

theorem pin_round_of_lipschitz_secant_energy {v : Tensor P} (d : ExtendedCertificateData k)
    (r : AdjointDefectEntry k) (cap : Fin k → ℝ → Space → ℝ) (L : Fin k → NNReal)
    (lipschitz : ∀ l σ, LipschitzWith (L l) (r.pins.potential l σ))
    (energy : EnergyChecks v m (Set.univ : Set (Fin k → ℝ)) (fun _ σ y => ∑ l, cap l σ y) r.pinRound)
    (pass : ∀ l σ y, ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0,
      0 < (secantMargin.eval (secantArgs (d.pin l σ y) (r.pins.potential l σ) y h (cap l σ y) ε)).get
        .here (fun i => Fin.elim0 i)) :
    ∀ c : Fin k → ℝ,
      periodLIntegral (fun σ y => matSq (∑ l, c l • (d.pin l σ y - fderiv ℝ (r.pins.potential l σ) y))) ≤
        ENNReal.ofReal (r.pinRound ^ 2 * ∑ l, c l ^ 2) :=
  pin_round_of_lipschitz_secant_bound d r cap L lipschitz energy.bound_const pass


end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
