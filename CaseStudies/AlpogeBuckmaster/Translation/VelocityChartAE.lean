import Translation.PressureTensorAE

namespace AlpogeBuckmaster.Translation.VelocityChart
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellCert.GivenFields (Spline heightRatio)
open Filter MeasureTheory Set
open private ae_chartCoord_ne ae_heightRatio_ne ae_not_mem_list ae_coord_sq_ne
  from Translation.PressureTensorAE
noncomputable section

/-- The selected chart polynomial is locally fixed on both axes. -/
def SplineInterior (P : ShapeParams) (S : Spline) (y : Space) : Prop :=
  chartCoord P y ∉ S.mesh.tBreaks ∧ heightRatio y ∉ S.mesh.xBreaks

def KeyInterior (P : ShapeParams) (A : KeyAmp) (y : Space) : Prop :=
  SplineInterior P A.radial y ∧ SplineInterior P A.polar y ∧
    SplineInterior P A.stream y ∧ SplineInterior P A.swirl y

def FieldInterior (P : ShapeParams) (D : TimeFieldData) (y : Space) : Prop :=
  (y 0 ≠ 0 ∨ y 1 ≠ 0) ∧ chartCoord P y ≠ P.origin.edge ∧
    ∀ κ ∈ D.keys, KeyInterior P (D.amp κ) y

theorem ae_splineInterior (P : ShapeParams) (S : Spline) (hL : 0 < P.chartLength) :
    ∀ᵐ y : Space ∂volume, SplineInterior P S y := by
  filter_upwards [ae_not_mem_list _ S.mesh.tBreaks (ae_chartCoord_ne P hL),
    ae_not_mem_list _ S.mesh.xBreaks ae_heightRatio_ne] using fun _ ht hx => And.intro ht hx

theorem ae_fieldInterior (P : ShapeParams) (D : TimeFieldData) (hL : 0 < P.chartLength) :
    ∀ᵐ y : Space ∂volume, FieldInterior P D y := by
  have keys : ∀ᵐ y : Space ∂volume, ∀ κ ∈ D.keys, KeyInterior P (D.amp κ) y := by
    apply (ae_ball_iff D.keys.finite_toSet.countable).2
    intro κ _
    let A := D.amp κ
    filter_upwards [ae_splineInterior P A.radial hL, ae_splineInterior P A.polar hL,
      ae_splineInterior P A.stream hL, ae_splineInterior P A.swirl hL]
    exact fun _ hr hp hs hw => ⟨hr,hp,hs,hw⟩
  filter_upwards [PressureShape.ae_offAxis, ae_chartCoord_ne P hL P.origin.edge, keys]
  exact fun _ ha ho hk => ⟨ha,ho,hk⟩

private def mirror (p : ℝ × ℝ) := (p.1,-p.2)

theorem planeNorm_planeOf (y : Space) : planeNorm (KnotZero.planeOf y) = ‖y‖ := by
  unfold planeNorm KnotZero.planeOf
  dsimp only
  rw [Real.sq_sqrt (by positivity)]
  have e := EuclideanSpace.real_norm_sq_eq y
  rw [Fin.sum_univ_three] at e
  rw [← e, Real.sqrt_sq (norm_nonneg _)]

theorem planeNorm_mirror (y : Space) : planeNorm (mirror (KnotZero.planeOf y)) = ‖y‖ := by
  rw [← planeNorm_planeOf y]
  simp only [planeNorm, mirror, neg_sq]

private theorem ae_radius_ne (r : ℝ) : ∀ᵐ y : Space ∂volume, ‖y‖ ≠ r := by
  have nul : volume (Metric.sphere (0 : Space) r) = 0 := Measure.addHaar_sphere volume _ _
  have good : ∀ᵐ y : Space ∂volume, y ∉ Metric.sphere 0 r :=
    ae_iff.2 (by simpa only [not_not, Set.ofPred_mem_eq] using nul)
  simpa only [Metric.mem_sphere, dist_zero_right] using good

private theorem ae_sphereKnots (P : ShapeParams) (bs : List ℝ) :
    ∀ᵐ y : Space ∂volume, KnotZero.planeOf y ∉ sphereKnots P bs ∧
      mirror (KnotZero.planeOf y) ∉ sphereKnots P bs := by
  have good := ae_not_mem_list (fun y : Space => ‖y‖) (bs.map (chartRadius P)) ae_radius_ne
  filter_upwards [good] with y hy
  constructor
  · rintro ⟨b,hb,e⟩
    rw [planeNorm_planeOf] at e
    exact hy (List.mem_map.mpr ⟨b,hb,e.symm⟩)
  · rintro ⟨b,hb,e⟩
    rw [planeNorm_mirror] at e
    exact hy (List.mem_map.mpr ⟨b,hb,e.symm⟩)

private theorem ae_coneKnots (bs : List ℝ) :
    ∀ᵐ y : Space ∂volume, KnotZero.planeOf y ∉ coneKnots bs ∧
      mirror (KnotZero.planeOf y) ∉ coneKnots bs := by
  filter_upwards [PressureShape.ae_offAxis,
    ae_not_mem_list heightRatio bs ae_heightRatio_ne,
    ae_not_mem_list heightRatio (bs.map Neg.neg) ae_heightRatio_ne] with y hy hxy hm
  have hzero : y ≠ 0 := by rintro rfl; simp at hy
  have hn := (norm_ne_zero_iff.mpr hzero)
  constructor
  · rintro ⟨b,hb,e⟩
    rw [planeNorm_planeOf] at e
    change y 2 = b*‖y‖ at e
    have slope : heightRatio y = b := (div_eq_iff hn).mpr e
    exact hxy (slope ▸ hb)
  · rintro ⟨b,hb,e⟩
    rw [planeNorm_mirror] at e
    change -(y 2) = b*‖y‖ at e
    have slope : heightRatio y = -b := (div_eq_iff hn).mpr (by linarith)
    exact hm (slope ▸ (List.mem_map.mpr ⟨b,hb,rfl⟩))

private theorem ae_splineKnots (P : ShapeParams) (S : Spline) :
    ∀ᵐ y : Space ∂volume, KnotZero.planeOf y ∉ splineKnots P S ∧
      mirror (KnotZero.planeOf y) ∉ splineKnots P S := by
  filter_upwards [ae_sphereKnots P S.mesh.tBreaks, ae_coneKnots S.mesh.xBreaks] with y hr hx
  exact ⟨fun h => h.elim hr.1 hx.1, fun h => h.elim hr.2 hx.2⟩

private theorem ae_keyKnots (P : ShapeParams) (A : KeyAmp) :
    ∀ᵐ y : Space ∂volume, KnotZero.planeOf y ∉ keyKnots P A ∧
      mirror (KnotZero.planeOf y) ∉ keyKnots P A := by
  filter_upwards [ae_splineKnots P A.radial, ae_splineKnots P A.polar,
    ae_splineKnots P A.stream, ae_splineKnots P A.swirl] with y hr hp hs hw
  simp only [keyKnots, Set.mem_union]
  tauto

/-- All sections removed by the paper's symmetric Hessian mask have zero volume. -/
theorem ae_awayFromMirrorKnots (P : ShapeParams) (D : TimeFieldData) :
    ∀ᵐ y : Space ∂volume, KnotZero.planeOf y ∉ mirrorKnots P D := by
  have hz : ∀ᵐ y : Space ∂volume, y 2 ≠ 0 := by
    filter_upwards [ae_coord_sq_ne 2 (fun _ => 0) measurable_const] with y hy
    exact fun e => hy (by simp [e])
  have keys : ∀ᵐ y : Space ∂volume, ∀ κ ∈ D.keys,
      KnotZero.planeOf y ∉ keyKnots P (D.amp κ) ∧
      mirror (KnotZero.planeOf y) ∉ keyKnots P (D.amp κ) := by
    exact (ae_ball_iff D.keys.finite_toSet.countable).2 (fun κ _ => ae_keyKnots P (D.amp κ))
  filter_upwards [PressureShape.ae_offAxis, hz, ae_sphereKnots P [P.origin.edge], keys] with y hy h2 ho hk
  have hp : (KnotZero.planeOf y).1 ≠ 0 := Real.sqrt_ne_zero'.mpr (by
    change 0 < y 0^2+y 1^2
    rcases hy with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h))
  have nonzero : KnotZero.planeOf y ≠ 0 := fun h => hp (congrArg Prod.fst h)
  have mirrorZero : mirror (KnotZero.planeOf y) ≠ 0 := fun h => hp (congrArg Prod.fst h)
  have a : KnotZero.planeOf y ∉ shapeKnots P D := by
    intro h
    simp only [shapeKnots, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Set.mem_iUnion, exists_prop] at h
    rcases h with ((((z|p)|e)|o)|⟨κ,hκ,hκ'⟩)
    · exact h2 z
    · exact hp p
    · exact nonzero e
    · exact ho.1 o
    · exact (hk κ hκ).1 hκ'
  have b : mirror (KnotZero.planeOf y) ∉ shapeKnots P D := by
    intro h
    simp only [shapeKnots, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Set.mem_iUnion, exists_prop] at h
    rcases h with ((((z|p)|e)|o)|⟨κ,hκ,hκ'⟩)
    · exact h2 (neg_eq_zero.mp z)
    · exact hp p
    · exact mirrorZero e
    · exact ho.2 o
    · exact (hk κ hκ).2 hκ'
  exact fun h => h.elim a b

theorem ae_knotZeroHess_eq (P : ShapeParams) (D : TimeFieldData) :
    ∀ᵐ y : Space ∂volume, ∀ σ : ℝ, knotZeroHess P D σ y = shapeHess P D σ y := by
  filter_upwards [ae_awayFromMirrorKnots P D] with y h σ
  simp [knotZeroHess, KnotZero.zeroOn, h]

end
end AlpogeBuckmaster.Translation.VelocityChart
