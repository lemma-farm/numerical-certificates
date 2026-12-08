import Translation.MirrorKnotMask
import Translation.FourierReferenceDerivatives

namespace AlpogeBuckmaster.Translation.ProfileField

open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open FourierReference MeasureTheory Filter
open scoped ContDiff Topology
open private conjugation from Translation.FourierReference
open private spaceFlip outputFlip key_reflect from Translation.FourierReferenceDerivatives
open private mem_keyOrbit from Translation.OrbitEvaluation

noncomputable section
set_option maxHeartbeats 1200000

theorem smoothKeys_of_representatives (P : ShapeParams) (J : GivenJetData) (σ : ℝ)
    (conj : ConjugateKeys P J.model) (flip : FlipKeys P J.model)
    (reps : ∀ κ ∈ J.keys, ∀ x, KnotZero.planeOf x ∉ mirrorKnots P J.model →
      ContDiffAt ℝ 2 (keyVector P κ (J.model.amp κ) σ) x)
    (y : Space) (hn : KnotZero.planeOf y ∉ mirrorKnots P J.model) :
    ∀ κ ∈ J.model.keys, ContDiffAt ℝ 2 (keyVector P κ (J.model.amp κ) σ) y := by
  let D := J.model
  have model_keys : D.keys = J.keys.biUnion keyOrbit := orbitClosure_biUnion J.keys
  have conj_smooth (k : FieldKey) (hk : k ∈ D.keys)
      (h : ContDiffAt ℝ 2 (keyVector P k (D.amp k) σ) y) :
      ContDiffAt ℝ 2 (keyVector P k.negKey (D.amp k.negKey) σ) y := by
    rw [show keyVector P k.negKey (D.amp k.negKey) σ =
      conjugation ∘ keyVector P k (D.amp k) σ from funext (conj k hk σ)]
    exact conjugation.toContinuousLinearMap.contDiff.contDiffAt.comp y h
  have flip_smooth (k : FieldKey) (hk : k ∈ D.keys)
      (h : ContDiffAt ℝ 2 (keyVector P k (D.amp k) σ) (flipPoint y)) :
      ContDiffAt ℝ 2 (keyVector P k.flipKey (D.amp k.flipKey) σ) y := by
    rw [key_reflect P D flip k hk σ]
    exact outputFlip.toContinuousLinearMap.contDiff.contDiffAt.comp y
      (h.comp y spaceFlip.toContinuousLinearMap.contDiff.contDiffAt)
  intro k hk
  obtain ⟨r,hr,orbit⟩ := Finset.mem_biUnion.mp (model_keys ▸ hk)
  have sub (u : FieldKey) (hu : u ∈ keyOrbit r) : u ∈ D.keys :=
    model_keys.symm ▸ Finset.mem_biUnion.mpr ⟨r,hr,hu⟩
  have rIn := sub r (mem_keyOrbit.mpr (Or.inl rfl))
  have fIn := sub r.flipKey (mem_keyOrbit.mpr (Or.inr (Or.inr (Or.inl rfl))))
  have displaced := flip_smooth r rIn (reps r hr _ (outsideMirror_flip hn))
  rcases mem_keyOrbit.mp orbit with h | h | h | h
  · rw [h]; exact reps r hr y hn
  · rw [h]; exact conj_smooth r rIn (reps r hr y hn)
  · rw [h]; exact displaced
  · rw [h]; exact conj_smooth r.flipKey fIn displaced

open Breakdown.AdjointDefect (secondDeriv)

theorem shapeHess_eq_of_smooth_keys (P : ShapeParams) (D : TimeFieldData) (σ : ℝ) (y : Space)
    (h : ∀ k ∈ D.keys, ContDiffAt ℝ 2 (keyVector P k (D.amp k) σ) y) :
    shapeHess P D σ y = secondDeriv (shapeInfoField P D σ) y := by
  let K (k : FieldKey) := keyVector P k (D.amp k) σ
  let L := ContinuousLinearMap.compL ℝ Space (Fin 3 → ℂ) Space realPartVec
  have nearby : ∀ᶠ x in 𝓝 y, ∀ k ∈ D.keys, DifferentiableAt ℝ (K k) x := by
    apply (Filter.eventually_all_finset _).mpr
    intro k hk
    filter_upwards [(h k hk).eventually (by norm_num)] with x hx
    exact hx.differentiableAt (by norm_num)
  have eq : (fun x => fderiv ℝ (shapeInfoField P D σ) x) =ᶠ[𝓝 y]
      (fun x => ∑ k ∈ D.keys, L (fderiv ℝ (K k) x)) := by
    filter_upwards [nearby] with x hx
    change fderiv ℝ (realPartVec ∘ fun z => ∑ k ∈ D.keys, K k z) x = _
    rw [realPartVec.fderiv_comp_left (DifferentiableAt.fun_sum hx), fderiv_fun_sum hx]
    exact map_sum L _ _
  have diff (k : FieldKey) (hk : k ∈ D.keys) :
      HasFDerivAt (fun z => L (fderiv ℝ (K k) z)) (L.comp (keyHess P k (D.amp k) σ y)) y := by
    have reg := (h k hk).fderiv_right (m:=1) (by norm_num)
    exact L.hasFDerivAt.comp y (reg.differentiableAt (by norm_num)).hasFDerivAt
  exact (((HasFDerivAt.fun_sum diff).congr_of_eventuallyEq eq).fderiv).symm

end
end AlpogeBuckmaster.Translation.ProfileField
