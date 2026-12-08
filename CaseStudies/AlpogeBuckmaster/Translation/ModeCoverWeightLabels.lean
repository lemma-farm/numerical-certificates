import Certificate.ModeCoverWeightLabels
import Translation.InstanceDataReflection
import Translation.ModeCover
import Translation.WeightEnclosureBounds

namespace AlpogeBuckmaster.Translation.WeightEnclosure.LabelAlignment

open NumericalCertificates RealNode ComplexNode
open Breakdown Breakdown.CertCell GivenShape
open InstanceData

theorem valid_of_mem (W : WeightEnclosure.Layout width c e m) (catalog : Finset Label)
    (order : ℕ) (s : ModeCoverLabels.Layout e m) (w : Tensor P) (ts : Tuple Tensor T)
    (h : (check W catalog order s).Mem w ts) : Valid W catalog order s := by
  unfold Region.Mem check at h
  have row := h.1 (fun i => Fin.elim0 i)
  change 0 < ((if Valid W catalog order s then 1 else 0 : ℤ) : ℝ) at row
  by_contra bad
  simp [bad] at row

theorem classOf_eq_classes (W : WeightEnclosure.Layout width c e m) (catalog : Finset Label)
    (order : ℕ) (s : ModeCoverLabels.Layout e m) (h : Valid W catalog order s) (ι : Label) :
    W.classOf (labelHarmonic s.azimuth ι) = classes W s (s.classify ι) := by
  by_cases mem : ι ∈ s.exceptions
  · rw [ModeCoverLabels.Layout.classify, dite_eq_left mem]
    rfl
  · rw [ModeCoverLabels.Layout.classify, dite_eq_right mem]
    apply classOf_eq_default_of_not_mem
    intro present
    exact mem (h.2.2.2.2.2 (Finset.mem_image.mpr
      ⟨_, present, ModeCoverLabels.inverseLabel_harmonic _ h.1 ι⟩))

theorem withWeightBounds_links (W : WeightEnclosure.Layout width c e m) (B : BoundLayout width e m)
    (w : Tensor (CVec width)) (D : CellLayerData k (Fin c) e m)
    (ef : (Fin k → ℝ) → Fin e → ℝ) (mf : (Fin k → ℝ) → Fin m → ℝ)
    (s : ModeCoverLabels.Layout e m) (h : Valid W B.labels D.azimuthOrder s) :
    ModeCover.LabelLinks (withWeightBounds W B w D ef mf) s (classes W s) :=
  ⟨h.1, h.2.1, fun _ _ => classOf_eq_classes W B.labels D.azimuthOrder s h,
    fun _ _ β => congrArg (fun a : Finset Label => (a : Set Label)) (h.2.2.1 β),
    fun _ _ β => congrArg (fun a : Finset Label => (a : Set Label)) (h.2.2.2.1 β),
    fun _ _ => h.2.2.2.2.1⟩

end AlpogeBuckmaster.Translation.WeightEnclosure.LabelAlignment
