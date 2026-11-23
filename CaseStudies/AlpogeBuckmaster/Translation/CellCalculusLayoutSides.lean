import Translation.CellCalculusLayoutGeometry

namespace AlpogeBuckmaster.Translation.CellCalculusLayout
open Breakdown.CertCell CellCalculus MeasureTheory
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
noncomputable section

variable {K : CellBox} {t : ℝ → ℝ → ℕ → ℕ → ℝ}

theorem face_width (hK : IsCellBox K) (e : Fin 4) : (face K t e).lo < (face K t e).hi := by
  fin_cases e <;> simp [face, hK.r_order.2, hK.z_order.2]

theorem face_valid (hK : IsCellBox K) (leading : ∀ a b, a < b → ∀ j, 0 < t a b j j)
    (e : Fin 4) : IsFaceSegment (face K t e) := by
  have h := face_width (t := t) hK e
  refine ⟨?_,h,fun j => (leading _ _ h j).ne'⟩
  fin_cases e <;> simp [face] <;> linarith [hK.r_order.2,hK.z_order.2]

theorem face_ordinary (hK : IsCellBox K) {axis : Bool} (haxis : K.r₁ = 0 ↔ axis = true)
    (e : Fin 4) (available : axis = true → e ≠ 0) :
    let S := face K t e
    (S.radial ∧ (S.level = K.r₁ ∨ S.level = K.r₂) ∧ K.z₁ ≤ S.lo ∧ S.hi ≤ K.z₂ ∧ S.level ≠ 0) ∨
    (¬ S.radial ∧ (S.level = K.z₁ ∨ S.level = K.z₂) ∧ K.r₁ ≤ S.lo ∧ S.hi ≤ K.r₂) := by
  have hout : K.r₂ ≠ 0 := (hK.r_order.1.trans_lt hK.r_order.2).ne'
  have hin : e = 0 → K.r₁ ≠ 0 := fun he hz => available (haxis.mp hz) he
  fin_cases e <;> simp [face,hout,hin] at *

theorem face_other (e : Fin 4) :
    let S := face K t e
    (S.radial → S.other = K.r₁+K.r₂-S.level) ∧
      (¬ S.radial → S.other = K.z₁+K.z₂-S.level) := by
  fin_cases e <;> simp [face]

theorem face_key_injective (hK : IsCellBox K) (e f : Fin 4)
    (radial : (face K t e).radial = (face K t f).radial)
    (level : (face K t e).level = (face K t f).level) : e = f := by
  fin_cases e <;> fin_cases f <;>
    simp_all [face,hK.r_order.2.ne,hK.r_order.2.ne',hK.z_order.2.ne,hK.z_order.2.ne']

theorem point_at_end (e : Fin 4) (j : Fin 2) :
    let S := face K t e
    point K (endPair e j) =
      if S.radial then (S.level,if j = 0 then S.lo else S.hi)
      else (if j = 0 then S.lo else S.hi,S.level) := by
  fin_cases e <;> fin_cases j <;> simp [face,endPair,point]

theorem cornerAt_none {axis : Bool} {p : Fin 2 × Fin 2} (h : cornerAt axis p = none) :
    axis = true ∧ p.1 = 0 := by
  by_cases drop : axis = true ∧ p.1 = 0
  · exact drop
  · simp [cornerAt,drop] at h

theorem cornerAt_some {axis : Bool} {p : Fin 2 × Fin 2} {c : Fin (cornerCount axis)}
    (h : cornerAt axis p = some c) : cornerTag axis c = p := by
  by_cases drop : axis = true ∧ p.1 = 0
  · simp [cornerAt,drop] at h
  · have hc : cornerIndex axis p = c := by simpa [cornerAt,drop] using h
    rw [← hc]
    exact cornerTag_index axis p (fun a b => drop ⟨a,b⟩)

theorem missing_end {axis : Bool} (haxis : K.r₁ = 0 ↔ axis = true)
    (e : Fin 4) (j : Fin 2) (available : axis = true → e ≠ 0)
    (h : cornerAt axis (endPair e j) = none) :
    ¬ (face K t e).radial ∧ j = 0 ∧ (face K t e).lo = 0 := by
  obtain ⟨ax,low⟩ := cornerAt_none h
  have nz := available ax
  have hz := haxis.mpr ax
  fin_cases e <;> simp_all [endPair,face]

theorem segment_tag {axis : Bool} {e : Fin 4} {s : Fin (sideCount axis)}
    (h : s ∈ sideSegments axis e) : sideTag axis s = e := by
  by_cases permit : axis = true → e ≠ 0
  · unfold sideSegments at h
    rw [dite_eq_left permit, Finset.mem_singleton] at h
    rw [h, sideTag_index]
  · unfold sideSegments at h
    rw [dite_eq_right permit] at h
    exact (Finset.notMem_empty _ h).elim

theorem segment_mem (axis : Bool) (s : Fin (sideCount axis)) : s ∈ sideSegments axis (sideTag axis s) := by
  unfold sideSegments
  rw [dite_eq_left (sideTag_allowed s), sideIndex_tag]
  exact Finset.mem_singleton_self _

theorem segment_disjoint {axis : Bool} {e : Fin 4} {s u : Fin (sideCount axis)}
    (hs : s ∈ sideSegments axis e) (hu : u ∈ sideSegments axis e) : s = u := by
  have eq := (segment_tag hs).trans (segment_tag hu).symm
  have same := congrArg Fin.val eq
  apply Fin.ext
  cases axis <;> simp [sideTag] at same <;> omega

variable (M : CellMesh) (m : ℕ) (i : Fin M.count) (axis : Bool) (b : CellBases)
  (coef : ℝ → ℝ → ℕ → ℕ → ℝ)

/-- Plane matching is exact because the two modes share each boundary table. -/
theorem plane_matched (ι ι' : ℤ × ℤ) :
    IsPlaneMatched (modeLayout M m i axis b coef ι) (modeLayout M m i axis b coef ι') := by
  constructor <;> intro s radial level <;> exact ⟨s,radial,level,rfl,rfl,rfl⟩

theorem gauge_placed (hK : IsCellBox (M.box i)) (ι : ℤ × ℤ) :
    let L := modeLayout M m i axis b coef ι
    L.gauge.radial → L.gauge.level ≠ 0 ∧ 0 ≤ min L.gauge.level L.gauge.other := by
  intro L _
  let K := M.box i
  change K.r₂ ≠ 0 ∧ 0 ≤ min K.r₂ (K.r₁+K.r₂-K.r₂)
  rw [add_sub_cancel_right]
  exact ⟨(hK.r_order.1.trans_lt hK.r_order.2).ne',le_min (hK.r_order.1.trans hK.r_order.2.le) hK.r_order.1⟩

theorem pressure_placed (hK : IsCellBox (M.box i)) (haxis : (M.box i).r₁ = 0 ↔ axis = true)
    (ortho : ∀ a b, a < b → ∀ j l,
      (∫ x in Set.Icc a b, (∑ d ∈ Finset.range (j+1), coef a b j d * x^d) *
        (∑ d ∈ Finset.range (l+1), coef a b l d * x^d)) = if j = l then 1 else 0)
    (ι : ℤ × ℤ) : let L := modeLayout M m i axis b coef ι
      IsPressureSegmentation L ∧ ∀ s, (L.presSegment s).radial → (L.presSegment s).level ≠ 0 := by
  intro L
  let K := M.box i
  have side (s : Fin (sideCount axis)) := face_ordinary (t := coef) hK haxis (sideTag axis s) (sideTag_allowed s)
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro s
    rcases side s with h|h
    · exact Or.inl ⟨h.1,h.2.1⟩
    · exact Or.inr ⟨h.1,h.2.1⟩
  · intro s s' ne radial level
    have tag := face_key_injective hK (sideTag axis s) (sideTag axis s') radial level
    exact (ne (segment_disjoint (segment_mem axis s) (by rw [tag]; exact segment_mem axis s'))).elim
  · intro u a z lev hlev
    rcases hlev with h | ⟨h,hne⟩
    · subst lev
      refine ⟨sideIndex axis 1 (fun _ => by decide),?_⟩
      simpa [L,modeLayout,face] using And.intro a z
    · subst lev
      have permit : axis = true → (0 : Fin 4) ≠ 0 := fun ax => (hne (haxis.mpr ax)).elim
      refine ⟨sideIndex axis 0 permit,?_⟩
      simpa [L,modeLayout,face] using And.intro a z
  · intro u a r lev hlev
    rcases hlev with h|h <;> subst lev
    · exact ⟨sideIndex axis 2 (fun _ => by decide),by simpa [L,modeLayout,face] using And.intro a r⟩
    · exact ⟨sideIndex axis 3 (fun _ => by decide),by simpa [L,modeLayout,face] using And.intro a r⟩
  · intro s hs
    rcases side s with h|h
    · exact ⟨h.2.2.1,h.2.2.2.1,(face_other (sideTag axis s)).1 hs⟩
    · exact (h.1 hs).elim
  · intro s hs
    rcases side s with h|h
    · exact (hs h.1).elim
    · exact ⟨h.2.2.1,h.2.2.2,(face_other (sideTag axis s)).2 hs⟩
  · intro s j l _ _
    exact ortho _ _ (face_width (t := coef) hK (sideTag axis s)) j l
  · intro s hs
    rcases side s with h|h
    · exact h.2.2.2.2
    · exact (h.1 hs).elim

end
end AlpogeBuckmaster.Translation.CellCalculusLayout
