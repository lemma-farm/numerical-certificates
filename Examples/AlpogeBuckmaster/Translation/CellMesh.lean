import Auxiliary.RowFamily
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.CellMesh
open NumericalCertificates MeasureTheory Breakdown.CertCell Breakdown.CellCert.CellAnalysis
noncomputable section

def decodeBox (w : Tensor (Data n)) (i : Fin n) : CellBox :=
  ⟨readWall w (wall i 0), readWall w (wall i 1), readWall w (wall i 2), readWall w (wall i 3)⟩

def decodeMesh (s : Layout n) (w : Tensor (Data n)) : Breakdown.CertCell.CellMesh where
  count := n
  box := decodeBox w
  resolved i := (s.cells i).resolved
  tested i := (s.cells i).tested
  band i := (s.cells i).band
  skeletonDeg i k := ((s.cells i).degree k).1
  volumeDeg i k := ((s.cells i).degree k).2

private theorem rectangles_apart (a b : CellBox)
    (h : a.r₂ ≤ b.r₁ ∨ b.r₂ ≤ a.r₁ ∨ a.z₂ ≤ b.z₁ ∨ b.z₂ ≤ a.z₁) :
    volume (a.rect ∩ b.rect) = 0 := by
  rw [CellBox.rect, CellBox.rect, Set.prod_inter_prod, Set.Icc_inter_Icc, Set.Icc_inter_Icc,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  have sep (u v x y : ℝ) (hs : v ≤ x ∨ y ≤ u) :
      ENNReal.ofReal ((v ⊓ y) - (u ⊔ x)) = 0 := by
    rw [ENNReal.ofReal_eq_zero, sub_nonpos]
    rcases hs with hx|hy
    · exact (inf_le_left.trans hx).trans le_sup_right
    · exact (inf_le_right.trans hy).trans le_sup_left
  rcases h with h|h|h|h
  · rw [sep _ _ _ _ (Or.inl h), zero_mul]
  · rw [sep _ _ _ _ (Or.inr h), zero_mul]
  · rw [sep a.z₁ a.z₂ b.z₁ b.z₂ (Or.inl h), mul_zero]
  · rw [sep a.z₁ a.z₂ b.z₁ b.z₂ (Or.inr h), mul_zero]

/-- For nondegenerate cells the four possible separator choices cover
every pair allowed by the paper, including intersections along a boundary. -/
theorem rectangles_apart_iff (a b : CellBox) (ha : IsCellBox a) (hb : IsCellBox b) :
    volume (a.rect ∩ b.rect) = 0 ↔
      a.r₂ ≤ b.r₁ ∨ b.r₂ ≤ a.r₁ ∨ a.z₂ ≤ b.z₁ ∨ b.z₂ ≤ a.z₁ := by
  refine ⟨?_, rectangles_apart a b⟩
  intro h
  by_contra! shared
  obtain ⟨hr,hr',hz,hz'⟩ := shared
  have r : max a.r₁ b.r₁ < min a.r₂ b.r₂ :=
    max_lt (lt_min ha.r_order.2 hr') (lt_min hr hb.r_order.2)
  have z : max a.z₁ b.z₁ < min a.z₂ b.z₂ :=
    max_lt (lt_min ha.z_order.2 hz') (lt_min hz hb.z_order.2)
  rw [CellBox.rect, CellBox.rect, Set.prod_inter_prod, Set.Icc_inter_Icc, Set.Icc_inter_Icc,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc] at h
  exact (mul_ne_zero (ENNReal.ofReal_pos.mpr (sub_pos.mpr r)).ne'
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr z)).ne') h

/-- Construct the complete IsCellMesh field of IsRowValues from a single
finite endpoint table and the checked finite mode data, including labels
outside the resolved set and all distinct pairs of cells. -/
theorem isCellMesh_of_witness (s : Layout n) (w : (certificate s).witness) :
    IsCellMesh (decodeMesh s w.val) := by
  have lab (i : Fin n) := (cell_of_witness s w i).1
  have symmDeg (i : Fin n) (k : Key) : (s.cells i).degree (-k) = (s.cells i).degree k := by
    by_cases hk : k ∈ (s.cells i).resolved
    · exact (lab i).2.2.2.2.2.2.2.2.2 k hk
    · have hn : -k ∉ (s.cells i).resolved := fun h => hk (by
        simpa using (lab i).2.2.1 (-k) h)
      simp [Cell.degree, hk, hn]
  have apart (i j : Fin n) (hij : i < j) :
      volume ((decodeBox w.val i).rect ∩ (decodeBox w.val j).rect) = 0 := by
    have h := separated_of_witness s w i j hij
    apply rectangles_apart
    cases e : s.separates i j with
    | left => exact Or.inl (by simpa [e, Separation.walls, decodeBox] using h)
    | right => exact Or.inr (Or.inl (by simpa [e, Separation.walls, decodeBox] using h))
    | below => exact Or.inr (Or.inr (Or.inl (by simpa [e, Separation.walls, decodeBox] using h)))
    | above => exact Or.inr (Or.inr (Or.inr (by simpa [e, Separation.walls, decodeBox] using h)))
  constructor
  · intro i
    obtain ⟨_,axis,width,bottom,height⟩ := cell_of_witness s w i
    have lo : 0 ≤ readWall w.val (wall i 0) := by
      cases e : (s.cells i).axis
      · exact (show 0 < readWall w.val (wall i 0) from by simpa [e] using axis).le
      · have he : readWall w.val (wall i 0) = 0 := by simpa [e] using axis
        exact he.ge
    exact ⟨⟨lo,width⟩,⟨bottom,height⟩⟩
  · intro i j hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact apart i j h
    · rw [Set.inter_comm]; exact apart j i h
  · exact fun i => (lab i).1
  · exact fun i => (lab i).2.1
  · exact fun i => (lab i).2.2.1
  · exact fun i => (lab i).2.2.2.1
  · exact fun i => (lab i).2.2.2.2.1
  · intro i axis k hk
    have ha := (cell_of_witness s w i).2.1
    have zero : readWall w.val (wall i 0) = 0 := axis
    have flag : (s.cells i).axis = true := by
      cases e : (s.cells i).axis
      · simp [e,zero] at ha
      · rfl
    exact (lab i).2.2.2.2.2.1 k hk flag
  · exact fun i => (lab i).2.2.2.2.2.2.1
  · exact fun i => (lab i).2.2.2.2.2.2.2.1
  · exact fun i => (lab i).2.2.2.2.2.2.2.2.1
  · exact fun i k => congrArg Prod.fst (symmDeg i k)
  · exact fun i k => congrArg Prod.snd (symmDeg i k)

end
end AlpogeBuckmaster.Translation.CellMesh

namespace AlpogeBuckmaster.Translation.RowFamily

/-- The shared row witness supplies the full mesh hypothesis in the authors'
IsRowValues. Its cell boxes are decoded from the common endpoint prefix. -/
theorem mesh_valid (s : Layout n) (w : (certificate s).witness) :
    Breakdown.CertCell.IsCellMesh (CellMesh.decodeMesh s.mesh (meshData s w.val)) :=
  CellMesh.isCellMesh_of_witness s.mesh (meshWitness s w)

end AlpogeBuckmaster.Translation.RowFamily
