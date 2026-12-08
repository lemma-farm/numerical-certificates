import PaperDefinitions

namespace AlpogeBuckmaster.Translation.CellModelSplit
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape MeasureTheory Set
open Breakdown.CellCert.CellAnalysis (cylPoint)
open Breakdown.CellCert.GivenFields (Spline)

private theorem ae_second_sq_ne (f : ℝ → ℝ) (hf : Measurable f) :
    ∀ᵐ p : ℝ × ℝ, p.2^2 ≠ f p.1 := by
  let s : Set (ℝ × ℝ) := {p | p.2^2 = f p.1}
  have hs : MeasurableSet s :=
    measurableSet_eq_fun (measurable_snd.pow_const _) (hf.comp measurable_fst)
  have hnull : volume s = 0 := by
    rw [Measure.volume_eq_prod]
    apply (Measure.measure_prod_null hs).2
    filter_upwards with x
    change volume {z : ℝ | z^2 = f x} = 0
    by_cases hx : 0 ≤ f x
    · apply measure_mono_null (t := {√(f x), -√(f x)})
      · intro z hz
        have h : z^2 = (√(f x))^2 := hz.trans (Real.sq_sqrt hx).symm
        simpa using eq_or_eq_neg_of_sq_eq_sq _ _ h
      · exact Set.Finite.measure_zero (by simp) _
    · have hempty : {z : ℝ | z^2 = f x} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro z hz
        exact hx (hz ▸ sq_nonneg z)
      simp [hempty]
  simpa [ae_iff, s] using hnull

private theorem ae_first_sq_ne (f : ℝ → ℝ) (hf : Measurable f) :
    ∀ᵐ p : ℝ × ℝ, p.1^2 ≠ f p.2 := by
  exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae (ae_second_sq_ne f hf)

private theorem ae_sphere (r : ℝ) : ∀ᵐ p : ℝ × ℝ, planeNorm p ≠ r := by
  let f := fun x : ℝ => r^2-x^2
  have hf : Measurable f := by unfold f; fun_prop
  filter_upwards [ae_second_sq_ne f hf] with p hp h
  apply hp
  have hn := congrArg (fun x : ℝ => x^2) h
  rw [planeNorm, Real.sq_sqrt (by positivity)] at hn
  dsimp [f]
  linarith

private theorem ae_cone (b : ℝ) : ∀ᵐ p : ℝ × ℝ, p.2 ≠ b * planeNorm p := by
  by_cases hb : b = 0
  · filter_upwards [ae_second_sq_ne (fun _ => 0) measurable_const] with p hp h
    apply hp
    simp [hb] at h
    simp [h]
  · let f := fun z : ℝ => z^2/b^2-z^2
    have hf : Measurable f := by unfold f; fun_prop
    filter_upwards [ae_first_sq_ne f hf] with p hp h
    apply hp
    have hn := congrArg (fun x : ℝ => x^2) h
    rw [mul_pow, planeNorm, Real.sq_sqrt (by positivity)] at hn
    dsimp [f]
    field_simp
    nlinarith [hn]

private theorem ae_list {ι : Type*} (l : List ι) (R : (ℝ × ℝ) → ι → Prop)
    (h : ∀ i, ∀ᵐ p : ℝ × ℝ, R p i) : ∀ᵐ p : ℝ × ℝ, ∀ i ∈ l, R p i := by
  induction l with
  | nil => simp
  | cons i l ih =>
    filter_upwards [h i,ih] with p hi hl
    simpa only [List.forall_mem_cons] using And.intro hi hl

private theorem ae_sphereKnots (P : ShapeParams) (l : List ℝ) :
    ∀ᵐ p : ℝ × ℝ, p ∉ sphereKnots P l := by
  filter_upwards [ae_list l (fun p b => planeNorm p ≠ chartRadius P b)
    (fun b => ae_sphere (chartRadius P b))] with p hp
  rintro ⟨b,hb,h⟩
  exact hp b hb h

private theorem ae_coneKnots (l : List ℝ) :
    ∀ᵐ p : ℝ × ℝ, p ∉ coneKnots l := by
  filter_upwards [ae_list l (fun p b => p.2 ≠ b * planeNorm p) ae_cone] with p hp
  rintro ⟨b,hb,h⟩
  exact hp b hb h

private theorem ae_splineKnots (P : ShapeParams) (S : Spline) :
    ∀ᵐ p : ℝ × ℝ, p ∉ splineKnots P S := by
  filter_upwards [ae_sphereKnots P S.mesh.tBreaks, ae_coneKnots S.mesh.xBreaks] with p hr hx
  simp [splineKnots, hr, hx]

private theorem ae_shapeKnots (P : ShapeParams) (D : TimeFieldData) :
    ∀ᵐ p : ℝ × ℝ, p ∉ shapeKnots P D := by
  have keys : ∀ᵐ p : ℝ × ℝ, ∀ κ ∈ D.keys, p ∉ keyKnots P (D.amp κ) := by
    apply (ae_ball_iff D.keys.finite_toSet.countable).2
    intro κ _
    let A := D.amp κ
    filter_upwards [ae_splineKnots P A.radial, ae_splineKnots P A.polar,
      ae_splineKnots P A.stream, ae_splineKnots P A.swirl] with p hr hp hs hw
    simp [keyKnots, A, hr, hp, hs, hw]
  filter_upwards [ae_first_sq_ne (fun _ => 0) measurable_const,
    ae_second_sq_ne (fun _ => 0) measurable_const, ae_sphereKnots P [P.origin.edge], keys] with p hr hz ho hk
  intro h
  simp only [shapeKnots, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    Set.mem_iUnion, exists_prop] at h
  rcases h with ((((h|h)|h)|h)|⟨κ,hκ,hm⟩)
  · exact hz (by simp [h])
  · exact hr (by simp [h])
  · exact hr (by simp [h])
  · exact ho h
  · exact hk κ hκ hm

private theorem shapeKnots_abs_fst (P : ShapeParams) (D : TimeFieldData) (p : ℝ × ℝ) :
    (|p.1|,p.2) ∈ shapeKnots P D ↔ p ∈ shapeKnots P D := by
  simp [shapeKnots, keyKnots, splineKnots, sphereKnots, coneKnots, planeNorm, sq_abs]

private theorem ae_mirror_shapeKnots (P : ShapeParams) (D : TimeFieldData) :
    ∀ᵐ p : ℝ × ℝ, (p.1,-p.2) ∉ shapeKnots P D := by
  have hp : MeasurePreserving (fun p : ℝ × ℝ => (p.1,-p.2)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact MeasurePreserving.prod (MeasurePreserving.id volume) (Measure.measurePreserving_neg volume)
  exact hp.quasiMeasurePreserving.ae (ae_shapeKnots P D)

private theorem planeOf_cylPoint (r θ z : ℝ) : KnotZero.planeOf (cylPoint r θ z) = (|r|,z) := by
  have sq : (r * Real.cos θ)^2+(r * Real.sin θ)^2 = r^2 := by
    calc
      _ = r^2*(Real.sin θ^2+Real.cos θ^2) := by ring
      _ = r^2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  norm_num [KnotZero.planeOf, cylPoint, PiLp.add_apply, PiLp.single_apply, sq, Real.sqrt_sq_eq_abs]

/-- Almost every plane point avoids all masked knots at every angle. -/
theorem ae_cylPoint_awayFromMirrorKnots (P : ShapeParams) (D : TimeFieldData) :
    ∀ᵐ p : ℝ × ℝ, ∀ θ : ℝ, KnotZero.planeOf (cylPoint p.1 θ p.2) ∉ mirrorKnots P D := by
  filter_upwards [ae_shapeKnots P D, ae_mirror_shapeKnots P D] with p hp hm θ
  rw [planeOf_cylPoint]
  intro h
  exact h.elim (fun hs => hp ((shapeKnots_abs_fst P D p).mp hs))
    (fun hs => hm ((shapeKnots_abs_fst P D (p.1,-p.2)).mp hs))

/-- The masked Hessian agrees with the shape Hessian on whole angular
orbits over almost every plane point, uniformly in time. -/
theorem ae_cylPoint_knotZeroHess_eq (P : ShapeParams) (D : TimeFieldData) :
    ∀ᵐ p : ℝ × ℝ, ∀ σ θ : ℝ,
      knotZeroHess P D σ (cylPoint p.1 θ p.2) = shapeHess P D σ (cylPoint p.1 θ p.2) := by
  filter_upwards [ae_cylPoint_awayFromMirrorKnots P D] with p hp σ θ
  simp [knotZeroHess, KnotZero.zeroOn, hp θ]

end AlpogeBuckmaster.Translation.CellModelSplit
