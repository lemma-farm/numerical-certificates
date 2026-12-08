module
public import PaperDefinitions

@[expose] public section

namespace AlpogeBuckmaster.Translation.RealRowGram
open Breakdown (Space)
open Breakdown.CellCert.CellAnalysis (cylPoint)
open MeasureTheory Set
noncomputable section

private abbrev Cartesian := (ℝ × ℝ) × ℝ

private def cartesian : Space ≃ᵐ Cartesian :=
  (((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3))).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)))).trans MeasurableEquiv.prodComm

private theorem cartesian_preserves_volume : MeasurePreserving cartesian := by
  have hprod : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))) := by
    refine ⟨MeasurableEquiv.measurable _, ?_⟩
    change Measure.map (Prod.map id (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))) _ = _
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod, ← Measure.map_prod_map _ _
      measurable_id (MeasurableEquiv.measurable _), Measure.map_id,
      (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).map_eq]
  exact Measure.measurePreserving_swap.comp (hprod.comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3)).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))))

private def polarProduct : Cartesian → Cartesian :=
  Prod.map polarCoord.symm id

private theorem cartesian_cylPoint (p : Cartesian) :
    cartesian (cylPoint p.1.1 p.1.2 p.2) = polarProduct p := by
  let y := cylPoint p.1.1 p.1.2 p.2
  change ((y ((2 : Fin 3).succAbove 0), y ((2 : Fin 3).succAbove 1)), y 2) = _
  have h0 : (2 : Fin 3).succAbove 0 = 0 := by decide
  have h1 : (2 : Fin 3).succAbove 1 = 1 := by decide
  simp [h0, h1, y, cylPoint, polarProduct, polarCoord, Prod.map, PiLp.add_apply]

private theorem polarProduct_source_full :
    polarCoord.source ×ˢ (univ : Set ℝ) =ᵐ[volume] (univ : Set Cartesian) := by
  rw [Measure.volume_eq_prod]
  have h : ∀ᵐ p ∂((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)),
      p ∈ polarCoord.source ×ˢ (univ : Set ℝ) := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (polarCoord.open_source.measurableSet.prod MeasurableSet.univ)).2
    filter_upwards [polarCoord_source_ae_eq_univ] with p hp
    have hmem : p ∈ polarCoord.source := by simpa using hp
    exact Filter.Eventually.of_forall fun z => ⟨hmem, mem_univ z⟩
  filter_upwards [h] with p hp
  exact ⟨fun _ => mem_univ p, fun _ => hp⟩

private theorem integral_polarProduct (f : Cartesian → ℝ) :
    (∫ x, f x) = ∫ p in polarCoord.target ×ˢ (univ : Set ℝ), p.1.1 * f (polarProduct p) := by
  let _ : Measure.IsAddHaarMeasure (volume : Measure Cartesian) := by
    change Measure.IsAddHaarMeasure ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ))
    infer_instance
  let L (p : Cartesian) : Cartesian →L[ℝ] Cartesian :=
    (fderivPolarCoordSymm p.1).prodMap (ContinuousLinearMap.id ℝ ℝ)
  have deriv (p : Cartesian) : HasFDerivAt polarProduct (L p) p :=
    HasFDerivAt.prodMap p (hasFDerivAt_polarCoord_symm p.1) (hasFDerivAt_id p.2)
  have det (p : Cartesian) : (L p).det = p.1.1 := by
    change (LinearMap.prodMap (fderivPolarCoordSymm p.1).toLinearMap
      (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).det = _
    rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one]
    exact det_fderivPolarCoordSymm p.1
  have inj : InjOn polarProduct (polarCoord.target ×ˢ (univ : Set ℝ)) := by
    intro x hx y hy eq
    have hz : (polarProduct x).2 = (polarProduct y).2 := congrArg Prod.snd eq
    exact Prod.ext (polarCoord.symm.injOn hx.1 hy.1 (congrArg Prod.fst eq)) hz
  have measurable : MeasurableSet (polarCoord.target ×ˢ (univ : Set ℝ)) :=
    polarCoord.open_target.measurableSet.prod MeasurableSet.univ
  have image : polarProduct '' (polarCoord.target ×ˢ (univ : Set ℝ)) =
      polarCoord.source ×ˢ (univ : Set ℝ) := by
    rw [polarProduct, Set.prodMap_image_prod, polarCoord.symm_image_target_eq_source, image_id]
  calc
    _ = ∫ x in polarProduct '' (polarCoord.target ×ˢ (univ : Set ℝ)), f x := by
      rw [image, setIntegral_congr_set polarProduct_source_full, setIntegral_univ]
    _ = ∫ p in polarCoord.target ×ˢ (univ : Set ℝ), |(L p).det| • f (polarProduct p) :=
      integral_image_eq_integral_abs_det_fderiv_smul volume measurable
        (fun p _ => (deriv p).hasFDerivWithinAt) inj f
    _ = _ := by
      apply setIntegral_congr_fun measurable
      intro p hp
      change |(L p).det| • f (polarProduct p) = p.1.1 * f (polarProduct p)
      rw [det, abs_of_pos hp.1.1, smul_eq_mul]

/-- Cartesian volume in the paper's cylindrical coordinates, with angular
interval from −π to π. The product Jacobian handles Bochner integrals directly. -/
theorem integral_cylinder (f : Space → ℝ) :
    (∫ y, f y) = ∫ p : ((ℝ × ℝ) × ℝ) in polarCoord.target ×ˢ (univ : Set ℝ),
      p.1.1 * f (cylPoint p.1.1 p.1.2 p.2) := by
  rw [← (cartesian_preserves_volume.symm cartesian).integral_comp' (f := cartesian.symm) f]
  rw [integral_polarProduct]
  congr 1
  funext p
  rw [← cartesian_cylPoint p, MeasurableEquiv.symm_apply_apply]

end
end AlpogeBuckmaster.Translation.RealRowGram
