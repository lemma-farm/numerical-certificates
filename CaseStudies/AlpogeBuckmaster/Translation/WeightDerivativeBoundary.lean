import PaperDefinitions

namespace AlpogeBuckmaster.Translation.WeightEnclosure

open Filter Set
open scoped ContDiff Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivatives of two locally smooth functions agree at any point incident
to an open region on which their values agree. -/
theorem iteratedFDeriv_eq_of_mem_closure {s : Set E} (hs : IsOpen s)
    {f g : E → F} {y : E} {k : ℕ} {n : ℕ∞ω} (hy : y ∈ closure s)
    (hf : ContDiffAt ℝ n f y) (hg : ContDiffAt ℝ n g y) (hk : k ≤ n)
    (h : EqOn f g s) :
    iteratedFDeriv ℝ k f y = iteratedFDeriv ℝ k g y := by
  have : (𝓝[s] y).NeBot := mem_closure_iff_clusterPt.mp hy
  refine tendsto_nhds_unique_of_eventuallyEq
    ((hf.continuousAt_iteratedFDeriv hk).continuousWithinAt (s := s))
    (hg.continuousAt_iteratedFDeriv hk).continuousWithinAt ?_
  filter_upwards [self_mem_nhdsWithin (a := y) (s := s)] with z hz
  exact ((h.eventuallyEq_of_mem (hs.mem_nhds hz)).iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds

/-- At a differentiability point, the derivative of a finite selection of
differentiable branches is a derivative of an incident branch. -/
theorem fderiv_eq_of_finite_branches {ι : Type*} [Finite ι] {s : ι → Set E}
    {f : E → F} {g : ι → E → F} {y : E} (hf : DifferentiableAt ℝ f y)
    (hg : ∀ i, DifferentiableAt ℝ (g i) y)
    (cover : ∀ᶠ z in 𝓝 y, ∃ i, z ∈ s i)
    (agree : ∀ i, EqOn f (g i) (s i)) :
    ∃ i, y ∈ closure (s i) ∧ fderiv ℝ f y = fderiv ℝ (g i) y := by
  classical
  have step (v : E) :
      ∃ i, y ∈ closure (s i) ∧ fderiv ℝ f y v = fderiv ℝ (g i) y v := by
    let line (t : ℝ) := y + t • v
    have hline : HasDerivAt line v 0 := by
      simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    have hzero : line 0 = y := by simp [line]
    have ht : Tendsto line (𝓝[≠] (0 : ℝ)) (𝓝 y) :=
      hzero ▸ hline.continuousAt.continuousWithinAt
    obtain ⟨i, hi⟩ := frequently_exists.mp (ht.eventually cover).frequently
    have hcl : y ∈ closure (s i) :=
      mem_closure_iff_frequently.mpr (ht.frequently hi)
    have heq : f y = g i y := tendsto_nhds_unique_of_frequently_eq
      hf.continuousAt (hg i).continuousAt (mem_closure_iff_frequently.mp hcl |>.mono (agree i))
    have h1 := (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hzero.symm)
    have h2 := ((hg i).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hzero.symm)
    refine ⟨i, hcl, tendsto_nhds_unique_of_frequently_eq
      (hasDerivAt_iff_tendsto_slope.mp h1) (hasDerivAt_iff_tendsto_slope.mp h2) ?_⟩
    exact hi.mono fun t hti => by simp [slope, hzero, heq, agree i hti]
  by_contra! h
  let I := {i // y ∈ closure (s i)}
  let d (i : I) : E →ₗ[ℝ] F := (fderiv ℝ f y - fderiv ℝ (g i) y : E →L[ℝ] F).toLinearMap
  have hn (i : I) : LinearMap.ker (d i) ≠ ⊤ := by
    intro he
    apply h i i.property
    ext v
    have hv : v ∈ LinearMap.ker (d i) := he.symm ▸ Submodule.mem_top
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ hn
  obtain ⟨i, hi, hvi⟩ := step v
  exact hv ⟨i, hi⟩ (sub_eq_zero.mpr hvi)

/-- A twice differentiable selection has the first and second derivatives of
the same incident branch. -/
theorem secondFDeriv_eq_of_finite_branches {ι : Type*} [Finite ι] {s : ι → Set E}
    {f : E → F} {g : ι → E → F} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hg : ∀ i, ContDiffAt ℝ 2 (g i) y)
    (cover : ∀ᶠ z in 𝓝 y, ∃ i, z ∈ s i)
    (agree : ∀ i, EqOn f (g i) (s i)) :
    ∃ i, y ∈ closure (s i) ∧ fderiv ℝ f y = fderiv ℝ (g i) y ∧
      iteratedFDeriv ℝ 2 f y = iteratedFDeriv ℝ 2 (g i) y := by
  let s' i := {z ∈ closure (s i) | fderiv ℝ f z = fderiv ℝ (g i) z}
  have df : ContDiffAt ℝ 1 (fderiv ℝ f) y := hf.fderiv_right_succ
  have dg (i) : ContDiffAt ℝ 1 (fderiv ℝ (g i)) y := (hg i).fderiv_right_succ
  have hd : ∀ᶠ z in 𝓝 y, ∃ i, z ∈ s' i := by
    have hfg : ∀ᶠ z in 𝓝 y, ∀ i, ContDiffAt ℝ 2 (g i) z :=
      eventually_all.mpr (fun i => (hg i).eventually (by decide))
    filter_upwards [hf.eventually (by decide), hfg, eventually_eventually_nhds.mpr cover]
      with z hz hgz hcover
    exact fderiv_eq_of_finite_branches (hz.differentiableAt (by decide))
      (fun i => (hgz i).differentiableAt (by decide)) hcover agree
  obtain ⟨i, hi, heq⟩ := fderiv_eq_of_finite_branches (df.differentiableAt (by decide))
    (fun i => (dg i).differentiableAt (by decide)) hd (fun _ _ hz => hz.2)
  refine ⟨i, closure_minimal (fun z (hz : z ∈ s' i) => hz.1) isClosed_closure hi, ?_, ?_⟩
  · exact tendsto_nhds_unique_of_frequently_eq df.continuousAt (dg i).continuousAt
      ((mem_closure_iff_frequently.mp hi).mono fun _ hz => hz.2)
  · ext v
    simp only [iteratedFDeriv_two_apply, heq]

end
end AlpogeBuckmaster.Translation.WeightEnclosure
