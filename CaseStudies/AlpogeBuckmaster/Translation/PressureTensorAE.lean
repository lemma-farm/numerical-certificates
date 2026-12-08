import Translation.PressureEvaluation

namespace AlpogeBuckmaster.Translation.PressureShape

open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation
open Breakdown.CellCert.GivenFields (Spline heightRatio)
open Filter MeasureTheory Set

noncomputable section

/-- A squared coordinate avoids any measurable value specified by the other
coordinates. Each section along that coordinate has at most two points. -/
private theorem ae_coord_sq_ne (i : Fin 3) (g : (Fin 2 → ℝ) → ℝ)
    (hg : Measurable g) :
    ∀ᵐ y : Space ∂volume, (y i)^2 ≠ g (fun j => y (i.succAbove j)) := by
  let s : Set ((Fin 2 → ℝ) × ℝ) := {p | p.2^2 = g p.1}
  have hs : MeasurableSet s :=
    measurableSet_eq_fun (measurable_snd.pow_const _) (hg.comp measurable_fst)
  have hnull : volume s = 0 := by
    change ((volume : Measure (Fin 2 → ℝ)).prod (volume : Measure ℝ)) s = 0
    apply (Measure.measure_prod_null hs).2
    filter_upwards with x
    change volume {z : ℝ | z^2 = g x} = 0
    by_cases hx : 0 ≤ g x
    · apply measure_mono_null (t := {√(g x), -√(g x)})
      · intro z hz
        have h : z^2 = (√(g x))^2 := hz.trans (Real.sq_sqrt hx).symm
        simpa using eq_or_eq_neg_of_sq_eq_sq _ _ h
      · exact Set.Finite.measure_zero (by simp) _
    · have hempty : {z : ℝ | z^2 = g x} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro z hz
        exact hx (hz ▸ sq_nonneg z)
      simp [hempty]
  have hav : ∀ᵐ p : (Fin 2 → ℝ) × ℝ ∂volume, p.2^2 ≠ g p.1 := by
    simpa [ae_iff, s] using hnull
  have hsplit := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  have hp := (Measure.measurePreserving_swap.comp
    (hsplit.comp (PiLp.volume_preserving_ofLp (ι := Fin 3)))).quasiMeasurePreserving.ae hav
  change ∀ᵐ y : Space ∂volume, (y i)^2 ≠ g (fun j => y (i.succAbove j)) at hp
  exact hp

theorem ae_offAxis : ∀ᵐ y : Space ∂volume, y 0 ≠ 0 ∨ y 1 ≠ 0 := by
  filter_upwards [ae_coord_sq_ne 0 (fun _ => 0) measurable_const] with y hy
  exact Or.inl fun h => hy (by simp [h])

private theorem ae_chartCoord_ne (P : ShapeParams) (hL : 0 < P.chartLength) (c : ℝ) :
    ∀ᵐ y : Space ∂volume, chartCoord P y ≠ c := by
  by_cases hc : c = 1
  · subst c
    filter_upwards with y
    intro h
    have hden := (add_pos_of_nonneg_of_pos (norm_nonneg y) hL).ne'
    have he := (div_eq_iff hden).1 h
    linarith
  · have hset : volume (Metric.sphere (0 : Space) (c * P.chartLength / (1-c))) = 0 :=
      Measure.addHaar_sphere volume _ _
    have havoid : ∀ᵐ y : Space ∂volume, y ∉ Metric.sphere 0 (c * P.chartLength / (1-c)) :=
      ae_iff.2 (by simpa only [not_not, Set.ofPred_mem_eq] using hset)
    filter_upwards [havoid] with y hy
    intro h
    apply hy
    rw [Metric.mem_sphere, dist_zero_right]
    apply (eq_div_iff (sub_ne_zero.mpr (Ne.symm hc))).2
    have he := (div_eq_iff (add_pos_of_nonneg_of_pos (norm_nonneg y) hL).ne').1 h
    linarith

private theorem ae_heightRatio_ne (c : ℝ) :
    ∀ᵐ y : Space ∂volume, heightRatio y ≠ c := by
  have product (y : Space) (hy : y 0 ≠ 0 ∨ y 1 ≠ 0) (he : heightRatio y = c) :
      y 2 = c * ‖y‖ := by
    have hn : y ≠ 0 := by
      rintro rfl
      simp at hy
    exact (div_eq_iff (norm_ne_zero_iff.mpr hn)).1 he
  by_cases hc : c = 0
  · subst c
    filter_upwards [ae_offAxis, ae_coord_sq_ne 2 (fun _ => 0) measurable_const] with y hy h2
    intro h
    have hzero := product y hy h
    exact h2 (by simp [hzero])
  · let g : (Fin 2 → ℝ) → ℝ := fun x => (x 1)^2 / c^2 - (x 0)^2 - (x 1)^2
    have hg : Measurable g := by
      unfold g
      fun_prop
    filter_upwards [ae_offAxis, ae_coord_sq_ne 0 g hg] with y hy hz
    intro h
    apply hz
    change (y 0)^2 = (y 2)^2 / c^2 - (y 1)^2 - (y 2)^2
    have he := congrArg (fun x : ℝ => x^2) (product y hy h)
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at he
    field_simp
    linarith

private theorem ae_not_mem_list (f : Space → ℝ) (a : List ℝ)
    (h : ∀ c, ∀ᵐ y : Space ∂volume, f y ≠ c) :
    ∀ᵐ y : Space ∂volume, f y ∉ a := by
  induction a with
  | nil => simp
  | cons c a ih =>
    filter_upwards [h c, ih] with y hy ht
    simp [hy, ht]

theorem ae_fieldAwayFromKnots (P : ShapeParams) (D : PressureFieldData)
    (hL : 0 < P.chartLength) :
    ∀ᵐ y : Space ∂volume, FieldAwayFromKnots P D y := by
  apply (ae_ball_iff D.keys.finite_toSet.countable).2
  intro κ _
  filter_upwards [ae_not_mem_list _ _ (ae_chartCoord_ne P hL),
    ae_not_mem_list _ _ ae_heightRatio_ne] using fun _ hT hX => And.intro hT hX

theorem ae_pressure_differentiableAt (R : ProfileShapeEntry k) (Pr : PressureShapeEntry k)
    (q : Fin k → ℝ) (σ : ℝ) (hL : 0 < R.params.chartLength)
    (hphase : ∀ᵐ y : Space ∂volume,
      DifferentiableAt ℝ (R.paramsAt q).radialPhase (‖y‖^2)) :
    ∀ᵐ y : Space ∂volume, DifferentiableAt ℝ (Pr.pressure R q σ) y := by
  have hcentre := ae_fieldAwayFromKnots (R.paramsAt q) Pr.centre hL
  have htangent := ae_all_iff.2 fun i : Fin k =>
    ae_fieldAwayFromKnots (R.paramsAt q) (Pr.tangent i) hL
  filter_upwards [hphase, ae_offAxis, hcentre, htangent] with y hP hA hC hT
  exact pressure_differentiableAt R Pr q σ y hL hP hA hC hT

end
end AlpogeBuckmaster.Translation.PressureShape
