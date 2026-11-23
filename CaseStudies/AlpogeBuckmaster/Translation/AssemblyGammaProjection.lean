import Translation.AssemblyGammaPolynomials

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open MvPolynomial MeasureTheory
noncomputable section

def radialHat (box : CellBox) : Poly := if box.r₁ = 0 then 1 else X 0

/-- The totalized division in the paper only changes the axis line, which has
zero planar measure. -/
theorem radialHat_ae (box : CellBox) :
    (fun p => (CellScalars.rHat box p : ℂ)) =ᵐ[volume.restrict box.rect]
      fun p => atPoint p (radialHat box) := by
  have ne : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ 0 := by
    rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae]
    · filter_upwards [(volume : Measure ℝ).ae_ne 0] with r hr
      exact Filter.Eventually.of_forall fun _ => hr
    · exact (measurableSet_singleton (0 : ℝ)).compl.preimage measurable_fst
  filter_upwards [ae_restrict_of_ae ne] with p hp
  by_cases h : box.r₁ = 0
  · simp [radialHat, h, CellScalars.rHat, CellBox.lineWeight, hp]
  · simp [radialHat, h, CellScalars.rHat, CellBox.lineWeight, atPoint]

theorem finitePair_line_eq (box : CellBox) (valid : IsCellBox box) (P Q : Poly) :
    finitePair box (lineWeight box) P Q =
      box.pairOn box.lineWeightFn (fun p => atPoint p P) (fun p => atPoint p Q) := by
  rw [finitePair_eq box valid]
  simp [CellBox.pairOn, CellBox.lineWeightFn]

private theorem norm_integrable (box : CellBox) (w P : Poly)
    (weight : ℝ × ℝ → ℝ) (h : ∀ p, atPoint p w = (weight p : ℂ)) :
    IntegrableOn (fun p => weight p * ‖atPoint p P‖ ^ 2) box.rect := by
  have hw : Continuous weight := by
    have e : weight = fun p => (atPoint p w).re := by
      funext p
      simp [h]
    rw [e]
    exact Complex.continuous_re.comp (continuous_atPoint _)
  exact (hw.mul ((continuous_atPoint _).norm.pow 2)).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

private theorem polyFn_sub {P Q : ℝ × ℝ → ℂ}
    (hp : P ∈ polyFn d d) (hq : Q ∈ polyFn d d) :
    (fun p => P p - Q p) ∈ polyFn d d := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  refine ⟨fun i j => a i j - b i j, fun p => ?_⟩
  change P p - Q p = _
  rw [ha p, hb p]
  simp_rw [sub_mul, Finset.sum_sub_distrib]

theorem polyLinear_mem {V : Type} [Fintype V] (F : V → AssemblyElimination.Coeff d) (x : V → ℂ) :
    (fun p => atPoint p (polyLinear (fun i => physical (F i)) x)) ∈ polyFn d d := by
  refine ⟨fun j l => ∑ v, x v * F v j l, fun p => ?_⟩
  simp only [polyLinear_at, physical_at, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem polyLinear_sub {V : Type} [Fintype V] (F G : V → Poly) (x : V → ℂ) :
    polyLinear F x - polyLinear G x = polyLinear (fun i => F i - G i) x := by
  simp only [polyLinear, mul_sub, Finset.sum_sub_distrib]

/-- A finite set of monomial normal equations suffices for all test polynomials
of the degree used by the paper's projection. -/
theorem finitePair_orthogonal (box : CellBox) (valid : IsCellBox box) (P : Poly)
    (h : ∀ j l : Fin (Q+1), finitePair box (lineWeight box) P (monomial j.val l.val) = 0)
    (T : ℝ × ℝ → ℂ) (hT : T ∈ polyFn Q Q) :
    box.pairOn box.lineWeightFn (fun p => atPoint p P) T = 0 := by
  obtain ⟨c, hc⟩ := hT
  have e : T = fun p => atPoint p (physical c) := by
    funext p
    rw [physical_at, hc]
  rw [e, ← finitePair_line_eq box valid]
  let F (a : Fin (Q+1) × Fin (Q+1)) := monomial a.1.val a.2.val
  let x (a : Fin (Q+1) × Fin (Q+1)) := c a.1 a.2
  have m : physical c = polyLinear F x := by
    rw [physical, polyLinear, Fintype.sum_prod_type]
  rw [m, finitePair_linear_right box valid]
  exact Finset.sum_eq_zero fun ⟨j, l⟩ _ => by simp [F, h]

private theorem pair_congr (box : CellBox) (m : ℝ × ℝ → ℝ) {f g T : ℝ × ℝ → ℂ}
    (h : f =ᵐ[volume.restrict box.rect] g) :
    box.pairOn m f T = box.pairOn m g T := by
  unfold CellBox.pairOn
  apply integral_congr_ae
  filter_upwards [h] with p hp
  rw [hp]

/-- The checked residual and the one using the paper's chosen projection have
equal weighted squared norms, including on axis cells. -/
theorem tailNormSq_eq (box : CellBox) (valid : IsCellBox box) (f : ℝ × ℝ → ℂ)
    (P C : Poly) (hf : f =ᵐ[volume.restrict box.rect] fun p => atPoint p P)
    (hC : (fun p => atPoint p C) ∈ polyFn Q Q)
    (ortho : ∀ j l : Fin (Q+1), finitePair box (lineWeight box) (P - C) (monomial j.val l.val) = 0) :
    box.tailNormSq Q f = (finitePair box (lineWeight box) (P - C) (P - C)).re := by
  classical
  let μ := volume.restrict box.rect
  have hp (B : Poly) :
      (fun p => f p - atPoint p B) =ᵐ[μ] fun p => atPoint p (P - B) := by
    filter_upwards [hf] with p he
    simp [he]
  have projected (T : ℝ × ℝ → ℂ) (hm : T ∈ polyFn Q Q) :
      box.pairOn box.lineWeightFn (fun p => f p - atPoint p C) T = 0 :=
    (pair_congr box _ (hp C)).trans (finitePair_orthogonal box valid (P - C) ortho T hm)
  have hex : ∃ B ∈ polyFn Q Q, ∀ T ∈ polyFn Q Q,
      box.pairOn box.lineWeightFn (fun p => f p - B p) T = 0 :=
    ⟨_, hC, projected⟩
  have spec : box.proj Q Q f ∈ polyFn Q Q ∧ ∀ T ∈ polyFn Q Q,
      box.pairOn box.lineWeightFn (fun p => f p - box.proj Q Q f p) T = 0 := by
    rw [CellBox.proj, dite_eq_left hex]
    exact hex.choose_spec
  obtain ⟨d, hd⟩ := spec.1
  let B := physical d
  have hB : box.proj Q Q f = fun p => atPoint p B := by
    funext p
    rw [show atPoint p B = _ from physical_at d p, ← hd p]
  have diffMem : (fun p => atPoint p (C - B)) ∈ polyFn Q Q := by
    simpa only [map_sub] using polyFn_sub hC (physical_mem d)
  have orthB : finitePair box (lineWeight box) (P - B) (C - B) = 0 := by
    rw [finitePair_line_eq box valid, ← pair_congr box _ (hp B)]
    have h := spec.2 _ diffMem
    simpa only [hB] using h
  have orthC : finitePair box (lineWeight box) (P - C) (C - B) = 0 := by
    rw [finitePair_line_eq box valid, ← pair_congr box _ (hp C)]
    exact projected _ diffMem
  have d0 : finitePair box (lineWeight box) (C - B) (C - B) = 0 := by
    rw [show C - B = (P - B) - (P - C) by abel] at ⊢
    rw [finitePair_sub_left box valid]
    have e : (P - B) - (P - C) = C - B := by abel
    rw [e, orthB, orthC, sub_zero]
  have nonneg : 0 ≤ᵐ[μ] fun p => box.lineWeight p.1 * ‖atPoint p (C - B)‖ ^ 2 := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc :
      MeasurableSet box.rect)] with p hmem
    have hr := valid.r_order.1.trans hmem.1.1
    have hw : 0 ≤ box.lineWeight p.1 := by
      by_cases h : box.r₁ = 0 <;> simp [CellBox.lineWeight, h, hr]
    exact mul_nonneg hw (sq_nonneg _)
  have vanishes : (fun p => box.lineWeight p.1 * ‖atPoint p (C - B)‖ ^ 2) =ᵐ[μ] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae nonneg
      (norm_integrable box (lineWeight box) (C - B) box.lineWeightFn (lineWeight_at box))).1
    change box.normSqOn box.lineWeightFn (fun p => atPoint p (C - B)) = 0
    have h := congrArg Complex.re d0
    rwa [finitePair_self_real box valid _ _ box.lineWeightFn (lineWeight_at box)] at h
  rw [finitePair_self_real box valid _ _ _ (lineWeight_at box)]
  unfold CellBox.tailNormSq CellBox.normSqOn
  rw [hB]
  apply integral_congr_ae
  filter_upwards [hf, vanishes] with p he hv
  change box.lineWeight p.1 * ‖atPoint p (C - B)‖ ^ 2 = 0 at hv
  rw [he, map_sub]
  rcases mul_eq_zero.mp hv with hw | hn
  · simp [CellBox.lineWeightFn, hw]
  · have zero : atPoint p (C - B) = 0 := by
      exact norm_eq_zero.mp ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hn)
    have equal : atPoint p C = atPoint p B := sub_eq_zero.mp (by simpa only [map_sub] using zero)
    simp only [equal, CellBox.lineWeightFn]

end
end AlpogeBuckmaster.Translation.AssemblyGamma
