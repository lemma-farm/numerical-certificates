import Certificate.CellCover
import Translation.CellMesh

namespace AlpogeBuckmaster.Translation.CellCover
open NumericalCertificates Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open TensorMap (pipeMaps_eval pairMaps_eval)
noncomputable section

def tests (ε H r z : ℝ) : Tuple Tensor Tests :=
  .cons (fun _ => ε) (.cons (fun _ => H) (.cons (fun _ => r) (.cons (fun _ => z) .nil)))

private def point (w : Tensor (CellMesh.Data n)) (r z : ℝ) : Tuple Tensor (Point n) :=
  .cons w (.cons (fun _ => r) (.cons (fun _ => z) .nil))

private theorem max_formula (a b : ℝ) : (a+b+Real.sqrt ((a-b)^2))/2 = max a b := by
  rw [Real.sqrt_sq_eq_abs]
  rcases le_total a b with h|h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private theorem min_formula (a b : ℝ) : (a+b-Real.sqrt ((a-b)^2))/2 = min a b := by
  rw [Real.sqrt_sq_eq_abs]
  rcases le_total a b with h|h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private def clearance (w : Tensor (CellMesh.Data n)) (r z : ℝ) (i : Fin n) : ℝ :=
  let b := CellMesh.decodeBox w i
  min (min (r-b.r₁) (b.r₂-r)) (min (z-b.z₁) (b.z₂-z))

private theorem cellClearance_eval (w : Tensor (CellMesh.Data n)) (r z : ℝ) (i : Fin n)
    (u : Coord []) : ((cellClearance i).eval (point w r z)).get .here u = clearance w r z i := by
  let read (j : Fin 4) := (CellRows.endpoint (.here : Slot (Point n) _) (CellMesh.wall i j)).eval (point w r z)
  have hread (j : Fin 4) (a : Coord []) : read j a = CellMesh.readWall w (CellMesh.wall i j) :=
    CellRows.endpoint_eval _ _ _ _
  let mn (a b : ℝ) := (a+b-Real.sqrt ((a-b)^2))/2
  change (∑ a : Coord [], ∑ b : Coord [], ∑ c : Coord [], ∑ d : Coord [],
    ∑ _ : Coord [], ∑ _ : Coord [],
      mn (mn (r-read 0 a) (read 1 b-r)) (mn (z-read 2 c) (read 3 d-z))) = _
  simp only [hread, mn, min_formula, clearance, CellMesh.decodeBox]
  simp [Coord]

private def best (w : Tensor (CellMesh.Data n)) (r z : ℝ) (cells : List (Fin n)) : ℝ :=
  cells.foldr (fun i acc => max (clearance w r z i) acc) (-1)

private theorem bestClearance_eval (w : Tensor (CellMesh.Data n)) (r z : ℝ)
    (cells : List (Fin n)) (u : Coord []) :
    ((bestClearance cells).eval (point w r z)).get .here u = best w r z cells := by
  induction cells with
  | nil => rfl
  | cons i cells ih =>
    simp only [bestClearance, pipeMaps_eval, pairMaps_eval]
    let a := ((cellClearance i).eval (point w r z)).get .here
    let b := ((bestClearance cells).eval (point w r z)).get .here
    change (∑ p : Coord [], ∑ q : Coord [], (a p + b q + Real.sqrt ((a p - b q)^2))/2) = _
    have hb (q : Coord []) : b q = best w r z cells := by
      have eq : q = u := by funext j; exact Fin.elim0 j
      rw [eq]
      exact ih
    simp only [max_formula, a, cellClearance_eval, hb]
    simp [Coord, best]

private def outside (H r z : ℝ) : ℝ := max (max (-r) (r-H)) (max (-z) (z-H))

private theorem pointArgs_eval (w : Tensor (CellMesh.Data n)) (ε H r z : ℝ) :
    (pointArgs n).eval (.cons w (tests ε H r z)) = point w r z := rfl

private theorem squareExclusion_eval (w : Tensor (CellMesh.Data n)) (ε H r z : ℝ) :
    (squareExclusion n).eval (.cons w (tests ε H r z)) =
      .cons (fun _ => outside H r z) (.cons (fun _ => ε) .nil) := by
  let mx (a b : ℝ) := (a+b+Real.sqrt ((a-b)^2))/2
  change Tuple.cons (F := Tensor) (a := R0) (fun _ => ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    mx (mx (-r) (r-H)) (mx (-z) (z-H))) (.cons (fun _ => ε) .nil : Tuple Tensor [R0]) = _
  simp [mx, max_formula, outside, Coord]

private theorem bestClearance_tuple (w : Tensor (CellMesh.Data n)) (r z : ℝ) (cells : List (Fin n)) :
    (bestClearance cells).eval (point w r z) = .cons (fun _ => best w r z cells) .nil := by
  have h (x : Tuple Tensor [R0]) : x = .cons (x.get .here) .nil := by
    cases x with | cons a tail => cases tail; rfl
  rw [h ((bestClearance cells).eval (point w r z))]
  congr 1
  funext u
  exact bestClearance_eval w r z cells u

private theorem marginCheck_eval (b o ε : ℝ) :
    marginCheck.eval (.cons (fun _ => b) (.cons (fun _ => o) (.cons (fun _ => ε) .nil))) =
      .cons (fun _ => max o (b+ε)) .nil := by
  change Tuple.cons (F := Tensor) (a := R0) (fun _ => ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    (o + (b + ε) + Real.sqrt ((o - (b + ε))^2))/2) .nil = _
  simp [max_formula, Coord]

private theorem checks_mem (w : Tensor (CellMesh.Data n)) (ε H r z : ℝ) :
    (checks n).Mem w (tests ε H r z) ↔
      0 < max (outside H r z) (best w r z (List.finRange n) + ε) := by
  unfold Region.Mem checks
  simp only [pipeMaps_eval, pairMaps_eval, pointArgs_eval, bestClearance_tuple, squareExclusion_eval,
    Tuple.append, marginCheck_eval, allPositive, and_true]
  exact ⟨fun h => h (fun j => Fin.elim0 j), fun h _ => h⟩

private theorem outside_nonpos (H r z : ℝ) :
    outside H r z ≤ 0 ↔ (r,z) ∈ Set.Icc 0 H ×ˢ Set.Icc 0 H := by
  change outside H r z ≤ 0 ↔ (0 ≤ r ∧ r ≤ H) ∧ (0 ≤ z ∧ z ≤ H)
  simp only [outside, max_le_iff, neg_nonpos, sub_nonpos]

private theorem clearance_nonneg (w : Tensor (CellMesh.Data n)) (r z : ℝ) (i : Fin n) :
    0 ≤ clearance w r z i ↔ (r,z) ∈ (CellMesh.decodeBox w i).rect := by
  simp only [clearance, CellBox.rect, le_min_iff, sub_nonneg, Set.mem_prod, Set.mem_Icc]

private theorem best_nonneg (w : Tensor (CellMesh.Data n)) (r z : ℝ) (cells : List (Fin n)) :
    0 ≤ best w r z cells ↔ ∃ i ∈ cells, 0 ≤ clearance w r z i := by
  induction cells with
  | nil => simp [best]
  | cons i cells ih =>
    change 0 ≤ max (clearance w r z i) (best w r z cells) ↔ _
    simp only [le_max_iff, ih, List.mem_cons]
    constructor
    · rintro (h|⟨j,hj,h⟩)
      · exact ⟨i,Or.inl rfl,h⟩
      · exact ⟨j,Or.inr hj,h⟩
    · rintro ⟨j,hj,h⟩
      rcases hj with rfl|hj
      · exact Or.inl h
      · exact Or.inr ⟨j,hj,h⟩

/-- The finite program checks exactly the closed-square coverage condition, even
for a square consisting of one point or an empty mesh. -/
theorem covers_iff (s : CellMesh.Layout n) (walls : Tensor (CellMesh.Data n)) (H : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∀ r z : ℝ, (checks n).Mem walls (tests ε H r z)) ↔
      ∀ p : ℝ × ℝ, p ∈ Set.Icc 0 H ×ˢ Set.Icc 0 H →
        ∃ i, p ∈ ((CellMesh.decodeMesh s walls).box i).rect := by
  constructor
  · intro h ⟨r,z⟩ hp
    have hout := (outside_nonpos H r z).2 hp
    have hb : 0 ≤ best walls r z (List.finRange n) := by
      apply (nonnegative_iff_positive_slack _).2
      intro ε he
      have checked := (checks_mem walls ε H r z).1 (h ε he r z)
      exact (lt_max_iff.mp checked).resolve_left (not_lt.mpr hout)
    obtain ⟨i,_,hi⟩ := (best_nonneg walls r z _).1 hb
    exact ⟨i,(clearance_nonneg walls r z i).1 hi⟩
  · intro h ε he r z
    apply (checks_mem walls ε H r z).2
    by_cases hp : (r,z) ∈ Set.Icc 0 H ×ˢ Set.Icc 0 H
    · obtain ⟨i,hi⟩ := h (r,z) hp
      have hi' := (clearance_nonneg walls r z i).2 hi
      have hb := (best_nonneg walls r z _).2 ⟨i,List.mem_finRange i,hi'⟩
      exact lt_max_iff.mpr (Or.inr (add_pos_of_nonneg_of_pos hb he))
    · have hout : 0 < outside H r z := lt_of_not_ge (mt (outside_nonpos H r z).1 hp)
      exact lt_max_iff.mpr (Or.inl hout)

theorem covers (s : CellMesh.Layout n) (walls : Tensor (CellMesh.Data n)) (H : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ r z : ℝ, (checks n).Mem walls (tests ε H r z)) :
    ∀ p : ℝ × ℝ, p ∈ Set.Icc 0 H ×ˢ Set.Icc 0 H →
      ∃ i, p ∈ ((CellMesh.decodeMesh s walls).box i).rect :=
  (covers_iff s walls H).1 h

end
end AlpogeBuckmaster.Translation.CellCover
