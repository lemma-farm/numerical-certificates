import Translation.CellCalculusLayoutSides

namespace AlpogeBuckmaster.Translation.CellCalculusLayout
open Breakdown.CertCell CellCalculus Breakdown.SteadyCert
open Breakdown.CellCert Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open MeasureTheory
noncomputable section

private theorem corner_valid (K : CellBox) (hK : IsCellBox K) {axis : Bool}
    (haxis : K.r₁ = 0 ↔ axis = true) (c : Fin (cornerCount axis)) :
    let p := point K (cornerTag axis c)
    (p.1 = K.r₁ ∨ p.1 = K.r₂) ∧ (p.2 = K.z₁ ∨ p.2 = K.z₂) ∧ p.1 ≠ 0 := by
  intro p
  have hin (h : (cornerTag axis c).1 = 0) : K.r₁ ≠ 0 :=
    fun hz => cornerTag_allowed c (haxis.mp hz) h
  have hout := (hK.r_order.1.trans_lt hK.r_order.2).ne'
  simp only [p,point]
  split <;> split <;> simp_all

private theorem face_side (K : CellBox) (t : ℝ → ℝ → ℕ → ℕ → ℝ) (e : Fin 4) :
    ((face K t e).radial ↔ e.val < 2) ∧
      (face K t e).level =
        (if e.val = 0 then K.r₁ else if e.val = 1 then K.r₂ else if e.val = 2 then K.z₁ else K.z₂) := by
  simp [face]

private theorem one_side_covers (K : CellBox) (t : ℝ → ℝ → ℕ → ℕ → ℝ) (e : Fin 4) (u : ℝ)
    (hu : if e.val < 2 then K.z₁ ≤ u ∧ u ≤ K.z₂ else K.r₁ ≤ u ∧ u ≤ K.r₂) :
    (face K t e).lo ≤ u ∧ u ≤ (face K t e).hi := by
  by_cases radial : e.val < 2 <;> simpa [face, radial] using hu

/-- Only the azimuth order is used by `IsHarmonicLayout` from this record. -/
private def harmonicData (m : ℕ) : FracCellData 0 0 := by
  have base : FracCertData 0 0 := by
    constructor
    · exact m
    all_goals exact default
  constructor
  · exact base
  all_goals exact default

/-- The layout validity proposition reads only these three fields. -/
private def harmonicScalars (modes : Finset ℤ) (low high : ℕ) : CellScalars := by
  constructor
  · exact low
  · exact high
  · exact 0
  · exact modes
  all_goals exact default

theorem harmonic_layout (M : CellMesh) (m : ℕ) (i : Fin M.count) (axis : Bool) (b : CellBases)
    (coef : ℝ → ℝ → ℕ → ℕ → ℝ) (ι : ℤ × ℤ)
    (hK : IsCellBox (M.box i)) (haxis : (M.box i).r₁ = 0 ↔ axis = true)
    (hBases : IsCellBases (M.box i) b)
    (leading : ∀ a b, a < b → ∀ j, 0 < coef a b j j)
    (ortho : ∀ a b, a < b → ∀ j l,
      (∫ x in Set.Icc a b, (∑ d ∈ Finset.range (j+1), coef a b j d * x^d) *
        (∑ d ∈ Finset.range (l+1), coef a b l d * x^d)) = if j = l then 1 else 0)
    (low : 1 ≤ (M.skeletonDeg i ι).toNat)
    (high : (M.skeletonDeg i ι).toNat + 1 ≤ M.volumeDeg i ι) :
    IsHarmonicLayout m (M.box i) b {ι.1} (modeLayout M m i axis b coef ι) := by
  let L := modeLayout M m i axis b coef ι
  let K := M.box i
  have sides (s : Fin (sideCount axis)) := face_valid hK leading (sideTag axis s)
  refine ⟨harmonicData m,harmonicScalars {ι.1} L.degSide L.degCoef,rfl,rfl,?_⟩
  change IsCellLayout (harmonicData m) K (harmonicScalars {ι.1} L.degSide L.degCoef) b L
  exact {
    order_eq := rfl
    box_eq := rfl
    bases_eq := rfl
    modes_eq := rfl
    degCoef_eq := rfl
    degSide_eq := rfl
    box_valid := hK
    bases_valid := hBases
    segment_valid := sides
    presSegment_valid := sides
    gauge_valid := by
      exact ⟨face_valid hK leading 1, (leading _ _ hK.z_order.2 0).ne', hK.z_order.1⟩
    segment_on_side := fun s => face_ordinary hK haxis (sideTag axis s) (sideTag_allowed s)
    segment_other_in_box := fun s => face_other (sideTag axis s)
    corner_is_corner := corner_valid K hK haxis
    corner_other := fun _ => ⟨rfl,rfl⟩
    segEnd_spec := by
      intro s e c hc
      change cornerAt axis (endPair (sideTag axis s) e) = some c at hc
      change point K (cornerTag axis c) = _
      rw [cornerAt_some hc]
      exact point_at_end (sideTag axis s) e
    segEnd_axis := fun s e h => missing_end haxis (sideTag axis s) e (sideTag_allowed s) h
    radial_test_const := fun s _ => (sides s).test_leading 0
    height_test_affine := fun s _ => ⟨(sides s).test_leading 0,(sides s).test_leading 1⟩
    degSide_pos := low
    degSide_le := high
    cellCorner_spec := by
      intro i j c h
      change cornerAt axis (i,j) = some c at h
      change point K (cornerTag axis c) = point K (i,j)
      rw [cornerAt_some h]
    cellCorner_axis := by
      intro i j h
      change cornerAt axis (i,j) = none at h
      obtain ⟨ax,zero⟩ := cornerAt_none h
      exact ⟨zero,haxis.mpr ax⟩
    sideSegments_spec := by
      intro e s h
      have same := segment_tag h
      change ((face K coef (sideTag axis s)).radial ↔ _) ∧ (face K coef (sideTag axis s)).level = _
      rw [same]
      exact face_side K coef e
    sideSegments_cover := by
      intro e he u hu
      have permit : axis = true → e ≠ 0 :=
        fun ax ez => he (congrArg Fin.val ez) (haxis.mpr ax)
      let s := sideIndex axis e permit
      have tag : sideTag axis s = e := sideTag_index axis e permit
      refine ⟨s,?_ ,?_⟩
      · change s ∈ sideSegments axis e
        rw [← tag]
        exact segment_mem axis s
      · change (face K coef (sideTag axis s)).lo ≤ u ∧ u ≤ (face K coef (sideTag axis s)).hi
        rw [tag]
        exact one_side_covers K coef e u hu
    sideSegments_disjoint := fun _ _ hs _ ht ne => (ne (segment_disjoint hs ht)).elim
    segments_on_sides := fun s => ⟨sideTag axis s,segment_mem axis s⟩
    segment_orthonormal := fun s j l _ _ => ortho _ _ (face_width hK (sideTag axis s)) j l }

end
end AlpogeBuckmaster.Translation.CellCalculusLayout
