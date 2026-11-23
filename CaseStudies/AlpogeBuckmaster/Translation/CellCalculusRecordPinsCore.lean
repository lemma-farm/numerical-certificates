import Translation.CellCalculusRecord

namespace AlpogeBuckmaster.Translation.CellCalculusRecord
open Breakdown.CertCell CellCalculus MeasureTheory
open Breakdown.CellCert.CellAnalysis
noncomputable section

abbrev PinProfile (D : CellLayerData k C nE nM) :=
  Fin D.mesh.count → Fin k → (ℤ × ℤ) → (ℝ × ℝ) → Fin 3 → Fin 3 → ℂ

/-- Use the exact pin coefficient throughout the closed cell and keep the
actuator and exterior fields from the compiled polynomial profile. -/
def withPinProfiles (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)
    (pins : PinProfile D) : CellCalculusEntry D := by
  classical
  exact { R with pairProfile := fun K g ι p a b =>
    match g with
    | .inl j => R.pairProfile K (.inl j) ι p a b
    | .inr j => if p ∈ (D.mesh.box K).rect then pins K j ι p a b
        else R.pairProfile K (.inr j) ι p a b }

@[simp] theorem withPinProfiles_actuator (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)
    (pins : PinProfile D) (K : Fin D.mesh.count) (i : Fin k) (ι : ℤ × ℤ)
    (p : ℝ × ℝ) (a b : Fin 3) :
    (withPinProfiles D R pins).pairProfile K (.inl i) ι p a b = R.pairProfile K (.inl i) ι p a b := rfl

theorem withPinProfiles_pin (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)
    (pins : PinProfile D) (K : Fin D.mesh.count) (i : Fin k) (ι : ℤ × ℤ)
    (p : ℝ × ℝ) (hp : p ∈ (D.mesh.box K).rect) (a b : Fin 3) :
    (withPinProfiles D R pins).pairProfile K (.inr i) ι p a b = pins K i ι p a b := by
  simp [withPinProfiles,hp]

theorem withPinProfiles_pin_ae (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)
    (pins : PinProfile D) (K : Fin D.mesh.count) (i : Fin k) (ι : ℤ × ℤ) (a b : Fin 3) :
    (fun p => (withPinProfiles D R pins).pairProfile K (.inr i) ι p a b)
      =ᵐ[volume.restrict (D.mesh.box K).rect] (fun p => pins K i ι p a b) := by
  have meas : MeasurableSet (D.mesh.box K).rect := measurableSet_Icc.prod measurableSet_Icc
  filter_upwards [ae_restrict_mem meas] with p hp
  exact withPinProfiles_pin D R pins K i ι p hp a b

abbrev PinProfilesRegular (D : CellLayerData k C nE nM) (pins : PinProfile D) : Prop :=
  ∀ K i ι, (∀ a b, AEStronglyMeasurable (fun p => pins K i ι p a b)
      (volume.restrict (D.mesh.box K).rect)) ∧
    ∃ c : ℝ, ∀ p ∈ (D.mesh.box K).rect, ∀ a b, ‖pins K i ι p a b‖ ≤ c

/-- The structural and scalar cell conditions carry over to the exact pin
trace; its regularity is checked on the same physical cell. -/
theorem withPinProfiles_conditions (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)
    (pins : PinProfile D) (regular : PinProfilesRegular D pins) (h : CellCalculusConditions D R) :
    CellCalculusConditions D (withPinProfiles D R pins) where
  axis_modes := h.axis_modes
  layouts_valid := h.layouts_valid
  leaves_valid := h.leaves_valid
  charges_valid := h.charges_valid
  box_link := h.box_link
  model_split := h.model_split
  period_model := h.period_model
  pair_profile_regular K g ι := by
    cases g with
    | inl i => exact h.pair_profile_regular K (.inl i) ι
    | inr i =>
      obtain ⟨meas,bound⟩ := regular K i ι
      obtain ⟨c, hc⟩ := bound
      exact ⟨fun a b => (meas a b).congr (withPinProfiles_pin_ae D R pins K i ι a b).symm,
        c,fun p hp a b => (withPinProfiles_pin D R pins K i ι p hp a b).symm ▸ hc p hp a b⟩
  pressure_placed := h.pressure_placed
  gauge_placed := h.gauge_placed
  plane_matched := h.plane_matched

end
end AlpogeBuckmaster.Translation.CellCalculusRecord
