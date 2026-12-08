import Translation.PinFourierInterior
import Translation.AssemblyEliminationPairing

namespace AlpogeBuckmaster.Translation.PinFourier
open Breakdown Breakdown.CertCell FourierReference MeasureTheory
open Breakdown.CellCert.CellAnalysis (CellBox)
open private allEntries entries_subset from Translation.PinFourierProfiles
open Classical
noncomputable section

variable {D : CellLayerData k C nE nM}

private theorem planeValue_continuousOn (mesh : IsCellMesh D.mesh) (K L : Fin D.mesh.count)
    (F : CellMatField D.mesh.count) (ι : Harmonic) (a b : Fin 3) :
    ContinuousOn (F.planeValue D.mesh.box L ι a b) (D.mesh.box K).rect := by
  apply (AssemblyElimination.cellPoly_continuous (F.comp L ι a b) (D.mesh.box L)).continuousOn.congr
  intro p hp
  have hz : 0 ≤ p.2 := (mesh.box_valid K).z_order.1.trans hp.2.1
  simp only [CellMatField.planeValue, labelValueAt, ite_eq_left hz]

private theorem project_continuousOn {V : Set (ℝ × ℝ)} {f : (ℝ × ℝ) → ℂ}
    (hf : ContinuousOn f V) (ξ η : Harmonic) :
    ContinuousOn (fun p => halfProject ξ η (f p)) V := by
  have a : ContinuousOn (fun p => if ξ = η then f p / 2 else 0) V := by
    by_cases e : ξ = η
    · simp only [ite_eq_left e]
      exact hf.div_const _
    · simp only [ite_eq_right e]
      exact continuousOn_const
  have b : ContinuousOn (fun p => if ξ = -η then starRingEnd ℂ (f p) / 2 else 0) V := by
    by_cases e : ξ = -η
    · simp only [ite_eq_left e]
      exact (Complex.continuous_conj.comp_continuousOn hf).div_const _
    · simp only [ite_eq_right e]
      exact continuousOn_const
  exact a.add b

private theorem sum_subset_bounded {I : Type} {V : Set (ℝ × ℝ)} (compact : IsCompact V)
    (S : Finset I) (f : I → (ℝ × ℝ) → ℂ) (cont : ∀ i, ContinuousOn (f i) V) :
    ∃ c : ℝ, ∀ T ⊆ S, ∀ p ∈ V, ‖∑ i ∈ T, f i p‖ ≤ c := by
  have bound (i : I) : ∃ c : ℝ, ∀ p ∈ V, ‖f i p‖ ≤ c :=
    compact.exists_bound_of_continuousOn (cont i)
  choose c hc using bound
  refine ⟨∑ i ∈ S, max 0 (c i), fun T ht p hp => ?_⟩
  calc
    _ ≤ ∑ i ∈ T, ‖f i p‖ := norm_sum_le T _
    _ ≤ ∑ i ∈ T, max 0 (c i) := Finset.sum_le_sum fun i _ => (hc i p hp).trans (le_max_right _ _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg ht fun i _ _ => le_max_left _ _

/-- Each signed harmonic is bounded on the whole closed rectangle, even when
the closed indicators select more than one cell. -/
theorem pinProfile_bounded (mesh : IsCellMesh D.mesh) (K : Fin D.mesh.count)
    (i : Fin k) (ι : Harmonic) (a b : Fin 3) :
    ∃ c : ℝ, ∀ p ∈ (D.mesh.box K).rect, ‖pinProfile D K i ι p a b‖ ≤ c := by
  let F := D.pinValues i
  let f (e : Entry D.mesh.count) (p : ℝ × ℝ) :=
    halfProject (labelHarmonic D.azimuthOrder ι) (labelHarmonic D.azimuthOrder e.2) (offAxisAmp F D.mesh.box p a b e)
  let g (e : Entry D.mesh.count × SpinIndex) (p : ℝ × ℝ) :=
    halfProject (labelHarmonic D.azimuthOrder ι) (axisHarmonic e) (axisAmp F D.mesh.box p a b e)
  have compact : IsCompact (D.mesh.box K).rect := isCompact_Icc.prod isCompact_Icc
  have offContinuous (e) : ContinuousOn (f e) (D.mesh.box K).rect :=
    project_continuousOn (planeValue_continuousOn mesh K e.1 F e.2 a b) _ _
  have axisContinuous (e) : ContinuousOn (g e) (D.mesh.box K).rect :=
    project_continuousOn
      (((planeValue_continuousOn mesh K e.1.1 F e.1.2 e.2.1 e.2.2.1).mul continuousOn_const).mul continuousOn_const) _ _
  obtain ⟨c, hc⟩ := sum_subset_bounded compact (allEntries F) f offContinuous
  obtain ⟨d, hd⟩ := sum_subset_bounded compact (allEntries F ×ˢ (Finset.univ : Finset SpinIndex)) g axisContinuous
  refine ⟨max c d, fun p hp => ?_⟩
  unfold pinProfile cellCoefficient
  split_ifs
  · apply (hd _ ?_ p hp).trans (le_max_right _ _)
    intro e he
    exact Finset.mem_product.mpr ⟨entries_subset F D.mesh.box p (Finset.mem_product.mp he).1, Finset.mem_univ _⟩
  · exact (hc _ (entries_subset F D.mesh.box p) p hp).trans (le_max_left _ _)

theorem pinProfile_regular (inst : Instance.IsPinInstance D) (m : D.azimuthOrder ≠ 0)
    (K : Fin D.mesh.count) (i : Fin k) (ι : Harmonic) (a b : Fin 3) :
    AEStronglyMeasurable (pinProfile D K i ι · a b) (volume.restrict (D.mesh.box K).rect) ∧
      ∃ c : ℝ, ∀ p ∈ (D.mesh.box K).rect, ‖pinProfile D K i ι p a b‖ ≤ c := by
  refine ⟨?_, pinProfile_bounded inst.mesh_valid K i ι a b⟩
  apply AEStronglyMeasurable.congr _ (pinProfile_ae_polynomial inst m K i ι a b).symm
  by_cases hm : ι ∈ (D.pinValues i).labels K
  · simp only [ite_eq_left hm]
    exact (AssemblyElimination.cellPoly_continuous _ _).aestronglyMeasurable
  · simp only [ite_eq_right hm]
    exact aestronglyMeasurable_const

end
end AlpogeBuckmaster.Translation.PinFourier
