import Translation.AssemblyRowProjectionMoments
import Auxiliary.TreeGaugeKernel

namespace AlpogeBuckmaster.Translation.AssemblyRows
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open MeasureTheory Matrix NumericalCertificates ComplexNode
noncomputable section

private theorem monomial_continuous {d : ℕ} (a : ProjectionPower d) : Continuous (projectionMonomial a) := by
  unfold projectionMonomial
  fun_prop

private theorem projectionPoly_continuous {d : ℕ} (c : ProjectionPower d → ℂ) :
    Continuous (projectionPoly c) :=
  continuous_finsetSum _ fun a _ => continuous_const.mul (monomial_continuous a)

private theorem lineWeight_continuous (K : CellBox) : Continuous (fun p => (K.lineWeightFn p : ℂ)) := by
  unfold CellBox.lineWeightFn CellBox.lineWeight
  by_cases h : K.r₁ = 0 <;> simp only [h, ite_true, ite_false] <;> fun_prop

private theorem poly_continuous (K : CellBox) (P : CellPoly) : Continuous (P.eval K) := by
  unfold CellPoly.eval CellBox.refR CellBox.refZ
  fun_prop

private theorem weighted_integrable (K : CellBox) {F G : ℝ × ℝ → ℂ}
    (hF : Continuous F) (hG : Continuous G) :
    IntegrableOn (fun p => (K.lineWeightFn p : ℂ) * F p * starRingEnd ℂ (G p)) K.rect := by
  have h := ((lineWeight_continuous K).mul hF).mul (Complex.continuous_conj.comp hG)
  exact h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

private theorem pair_congr_source (K : CellBox) {F G : ℝ × ℝ → ℂ}
    (h : F =ᵐ[volume.restrict K.rect] G) (T : ℝ × ℝ → ℂ) :
    K.pairOn K.lineWeightFn F T = K.pairOn K.lineWeightFn G T := by
  apply integral_congr_ae
  filter_upwards [h] with p hp
  rw [hp]

private theorem pair_sub_source (K : CellBox) {F G T : ℝ × ℝ → ℂ}
    (hF : Continuous F) (hG : Continuous G) (hT : Continuous T) :
    K.pairOn K.lineWeightFn (fun p => F p - G p) T =
      K.pairOn K.lineWeightFn F T - K.pairOn K.lineWeightFn G T := by
  unfold CellBox.pairOn
  simp only [mul_sub, sub_mul]
  exact integral_sub (weighted_integrable K hF hT) (weighted_integrable K hG hT)

private theorem pair_projectionPoly (K : CellBox) (valid : IsCellBox K) {d : ℕ}
    (c : ProjectionPower d → ℂ) (a : ProjectionPower d) :
    K.pairOn K.lineWeightFn (projectionPoly c) (projectionMonomial a) =
      (projectionGram K d *ᵥ c) a := by
  unfold CellBox.pairOn mulVec dotProduct
  simp_rw [projectionPoly, Finset.mul_sum, Finset.sum_mul]
  let term (b : ProjectionPower d) p :=
    (K.lineWeightFn p : ℂ) * (c b * projectionMonomial b p) * starRingEnd ℂ (projectionMonomial a p)
  rw [integral_finsetSum _ (f := term) (fun b _ => weighted_integrable K
    (continuous_const.mul (monomial_continuous b)) (monomial_continuous a))]
  apply Finset.sum_congr rfl
  intro b _
  rw [projectionGram_eq K valid d, CellBox.pairOn, mul_comm _ (c b), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  unfold term
  ring

private theorem pair_expand_test (K : CellBox) {d : ℕ} (F : ℝ × ℝ → ℂ) (hF : Continuous F)
    (t : ProjectionPower d → ℂ) :
    K.pairOn K.lineWeightFn F (projectionPoly t) =
      ∑ a, starRingEnd ℂ (t a) * K.pairOn K.lineWeightFn F (projectionMonomial a) := by
  unfold CellBox.pairOn
  simp_rw [projectionPoly, map_sum, map_mul, Finset.mul_sum]
  let term (a : ProjectionPower d) p :=
    (K.lineWeightFn p : ℂ) * F p * (starRingEnd ℂ (t a) * starRingEnd ℂ (projectionMonomial a p))
  rw [integral_finsetSum _ (f := term)]
  · apply Finset.sum_congr rfl
    intro a _
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    unfold term
    ring
  · intro a _
    have ha : Continuous (fun p => t a * projectionMonomial a p) :=
      continuous_const.mul (monomial_continuous a)
    simpa only [term, map_mul, IntegrableOn] using weighted_integrable K hF ha

private theorem projectionMonomial_mem {d : ℕ} (a : ProjectionPower d) :
    projectionMonomial a ∈ polyFn d d := by
  classical
  let c (b : ProjectionPower d) : ℂ := if b = a then 1 else 0
  have eq : projectionPoly c = projectionMonomial a := by
    funext p
    simp [projectionPoly, c, ite_mul]
  rw [← eq]
  exact projectionPoly_mem c

private theorem pair_residual (K : CellBox) (valid : IsCellBox K)
    (P : CellPoly) {F : ℝ × ℝ → ℂ} (hF : F =ᵐ[volume.restrict K.rect] P.eval K)
    {d : ℕ} (c : ProjectionPower d → ℂ) (a : ProjectionPower d) :
    K.pairOn K.lineWeightFn (fun p => F p - projectionPoly c p) (projectionMonomial a) =
      projectionLoad K P d a - (projectionGram K d *ᵥ c) a := by
  have eq : (fun p => F p - projectionPoly c p) =ᵐ[volume.restrict K.rect]
      (fun p => P.eval K p - projectionPoly c p) :=
    hF.mono fun x hp => congrArg (fun z => z - projectionPoly c x) hp
  rw [pair_congr_source K eq, pair_sub_source K (poly_continuous K P) (projectionPoly_continuous c)
    (monomial_continuous a), ← projectionLoad_eq K valid P d, pair_projectionPoly K valid c]

def projectionIndex (d : ℕ) : ProjectionPower d ≃ Fin ((d+1)*(d+1)) := finProdFinEquiv

/-- The supplied inverse acts on the same Gram matrix as the normal equations. -/
structure ProjectionChecks (K : CellBox) (source : CellPoly) (d : ℕ)
    (coef : ProjectionPower d → ℂ) (inv : Matrix (ProjectionPower d) (ProjectionPower d) ℂ) : Prop where
  normal : TreeGauge.EntriesVanish (fun o : Coord [(d+1)*(d+1), 1] =>
    let a := (projectionIndex d).symm (o 0)
    projectionLoad K source d a - (projectionGram K d *ᵥ coef) a)
  inverse : TreeGauge.EntriesVanish (fun o : Coord
      [(d+1)*(d+1), (d+1)*(d+1)] =>
    let a := (projectionIndex d).symm (o 0)
    let b := (projectionIndex d).symm (o 1)
    (inv * projectionGram K d) a b - (1 : Matrix (ProjectionPower d) (ProjectionPower d) ℂ) a b)

/-- The verified normal equations determine the paper’s chosen polynomial even
when the source and its coefficient model agree only almost everywhere. -/
theorem proj_eq_of_checks (K : CellBox) (valid : IsCellBox K)
    {F : ℝ × ℝ → ℂ} {source : CellPoly} (hF : F =ᵐ[volume.restrict K.rect] source.eval K)
    {d : ℕ} {coef : ProjectionPower d → ℂ} {inv : Matrix (ProjectionPower d) (ProjectionPower d) ℂ}
    (h : ProjectionChecks K source d coef inv) :
    K.proj d d F = projectionPoly coef := by
  have hn : ∀ a, projectionLoad K source d a - (projectionGram K d *ᵥ coef) a = 0 := by
    intro a
    have hv := h.normal.at (projectionIndex d a) ⟨0, by decide⟩
    change projectionLoad K source d ((projectionIndex d).symm (projectionIndex d a)) -
      (projectionGram K d *ᵥ coef) ((projectionIndex d).symm (projectionIndex d a)) = 0 at hv
    simpa only [Equiv.symm_apply_apply] using hv
  have hinv : inv * projectionGram K d = 1 := by
    ext a b
    have hv := h.inverse.at (projectionIndex d a) (projectionIndex d b)
    change (inv * projectionGram K d) ((projectionIndex d).symm (projectionIndex d a)) ((projectionIndex d).symm (projectionIndex d b)) -
      (1 : Matrix (ProjectionPower d) (ProjectionPower d) ℂ)
        ((projectionIndex d).symm (projectionIndex d a)) ((projectionIndex d).symm (projectionIndex d b)) = 0 at hv
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hv
    exact sub_eq_zero.mp hv
  have horth : ∃ Q ∈ polyFn d d,
      ∀ T ∈ polyFn d d, K.pairOn K.lineWeightFn (fun p => F p - Q p) T = 0 := by
    refine ⟨projectionPoly coef, projectionPoly_mem coef, ?_⟩
    intro T hT
    obtain ⟨t, rfl⟩ := exists_projectionPoly hT
    have eq : (fun p => F p - projectionPoly coef p) =ᵐ[volume.restrict K.rect]
        (fun p => source.eval K p - projectionPoly coef p) :=
      hF.mono fun x hp => congrArg (fun z => z - projectionPoly coef x) hp
    have hc : Continuous (fun p => source.eval K p - projectionPoly coef p) :=
      (poly_continuous K source).sub (projectionPoly_continuous coef)
    rw [pair_congr_source K eq, pair_expand_test K _ hc]
    apply Finset.sum_eq_zero
    intro a _
    rw [← pair_congr_source K eq, pair_residual K valid source hF, hn, mul_zero]
  rw [CellBox.proj, dite_eq_left horth]
  obtain ⟨c, hc⟩ := exists_projectionPoly horth.choose_spec.1
  have hnormal : projectionGram K d *ᵥ c = projectionGram K d *ᵥ coef := by
    funext a
    have orth := horth.choose_spec.2 (projectionMonomial a) (projectionMonomial_mem a)
    rw [hc, pair_residual K valid source hF] at orth
    exact (sub_eq_zero.mp orth).symm.trans (sub_eq_zero.mp (hn a))
  rw [hc]
  congr 1
  have hi := congrArg (inv *ᵥ ·) hnormal
  simpa only [mulVec_mulVec, hinv, one_mulVec] using hi

end
end AlpogeBuckmaster.Translation.AssemblyRows
