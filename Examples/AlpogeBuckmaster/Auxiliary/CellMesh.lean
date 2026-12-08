import Certificate.CellMesh
import Auxiliary.CellRows

namespace AlpogeBuckmaster.Translation.CellMesh
open NumericalCertificates
noncomputable section

def readWall (w : Tensor (Data n)) (j : Fin (4*n)) : ℝ := (w (vecCoord j)).re

private def origin : Coord [] := fun i => Fin.elim0 i
private def test (ε : ℝ) : Tuple Tensor [R0] := .cons (fun _ => ε) .nil

attribute [local irreducible] Region.Mem

private theorem member_of_fold {P : TensorTy} {T : List TensorTy} (rs : List (Region P T))
    (tail : Region P T) (w : Tensor P) (x : Tuple Tensor T)
    (h : (rs.foldr Region.inter tail).Mem w x) : ∀ r ∈ rs, r.Mem w x := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨hr,ht⟩ := (Region.inter_mem _ _ _ _).1 h
    intro r' hr'
    rcases List.mem_cons.mp hr' with e|e
    · exact e ▸ hr
    · exact ih ht r' e

private theorem checked (s : Layout n) (w : (certificate s).witness) (r : Region (Data n) [R0])
    (hr : r ∈ checks s) (ε : ℝ) (he : 0 < ε) : r.Mem w.val (test ε) := by
  have hp : (certificate s).premise.Mem w.val (test ε) := by
    unfold Region.Mem
    exact ⟨fun _ => he,trivial⟩
  exact member_of_fold (checks s) _ w.val (test ε) (w.property _ hp) r hr

private def entry (w : Tensor (Data n)) (j : Fin (4*n)) (u : Coord []) : ℝ :=
  (CellRows.endpoint (.here : Slot [Data n] _) j).eval (.cons w .nil) u

private theorem entry_eq (w : Tensor (Data n)) (j : Fin (4*n)) (u : Coord []) :
    entry w j u = readWall w j := CellRows.endpoint_eval (.here : Slot [Data n] _) (.cons w .nil) j u

private theorem cell_rows (i : Fin n) (axis valid : Bool) (w : Tensor (Data n)) (ε : ℝ)
    (h : (cellChecks i axis valid).Mem w (test ε)) :
    let b := fun k => readWall w (wall i k)
    valid = true ∧ (0 < if axis then ε-|b 0| else b 0) ∧
      0 < b 1 - b 0 ∧ 0 < b 2 + ε ∧ 0 < b 3 - b 2 := by
  intro b
  unfold Region.Mem at h
  have lab := h.1 origin
  have lower := h.2.1 origin
  have width := h.2.2.1 origin
  have bottom := h.2.2.2.1 origin
  have height := h.2.2.2.2.1 origin
  constructor
  · cases valid
    · exact ((lt_irrefl (0 : ℝ)) (show 0 < (0 : ℝ) from lab)).elim
    · rfl
  constructor
  · cases axis
    · change 0 < ∑ v : Coord [], ∑ _ : Coord [], entry w (wall i 0) v at lower
      simpa [b, entry_eq, Coord] using lower
    · change 0 < ∑ v : Coord [], ∑ _ : Coord [], (ε-Real.sqrt ((entry w (wall i 0) v)^2)) at lower
      simpa [b, entry_eq, Coord, Real.sqrt_sq_eq_abs] using lower
  change 0 < ∑ u : Coord [], ∑ v : Coord [], (entry w (wall i 1) u - entry w (wall i 0) v) at width
  change 0 < ∑ u : Coord [], ∑ _ : Coord [], (entry w (wall i 2) u + ε) at bottom
  change 0 < ∑ u : Coord [], ∑ v : Coord [], (entry w (wall i 3) u - entry w (wall i 2) v) at height
  simpa [b, entry_eq, Coord] using And.intro width (And.intro bottom height)

/-- The checks give the finite label conditions, valid endpoints and the
branch used to impose the special conditions on the axis. -/
theorem cell_of_witness (s : Layout n) (w : (certificate s).witness) (i : Fin n) :
    let b := fun k => readWall w.val (wall i k)
    (s.cells i).labelsValid ∧ (if (s.cells i).axis then b 0 = 0 else 0 < b 0) ∧
      b 0 < b 1 ∧ 0 ≤ b 2 ∧ b 2 < b 3 := by
  let b := fun k => readWall w.val (wall i k)
  let r := cellChecks i (s.cells i).axis (decide (s.cells i).labelsValid)
  have mem : r ∈ checks s := by
    unfold checks
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  have tests (ε : ℝ) (he : 0 < ε) := cell_rows _ _ _ _ ε (checked s w r mem ε he)
  have one := tests 1 zero_lt_one
  refine ⟨of_decide_eq_true one.1, ?_, sub_pos.mp one.2.2.1, (nonnegative_iff_positive_slack _).2
    (fun ε he => (tests ε he).2.2.2.1), sub_pos.mp one.2.2.2.2⟩
  cases ha : (s.cells i).axis
  · simpa [ha] using one.2.1
  · have hall : ∀ ε : ℝ, 0 < ε → 0 < -|b 0| + ε := by
      intro ε he
      simpa [ha, sub_eq_add_neg, add_comm] using (tests ε he).2.1
    have Bound := (nonnegative_iff_positive_slack _).2 hall
    exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))

theorem separated_of_witness (s : Layout n) (w : (certificate s).witness)
    (i j : Fin n) (hij : i < j) :
    let ij := (s.separates i j).walls i j
    readWall w.val ij.1 ≤ readWall w.val ij.2 := by
  let ij := (s.separates i j).walls i j
  have mem : pairCheck s i j ∈ checks s := by
    unfold checks
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr
      ⟨j,List.mem_filter.mpr ⟨List.mem_finRange j,decide_eq_true hij⟩,rfl⟩⟩
  apply sub_nonneg.mp
  apply (nonnegative_iff_positive_slack _).2
  intro ε he
  have h := checked s w (pairCheck s i j) mem ε he
  unfold Region.Mem at h
  have positive := h.1 origin
  change 0 < ∑ u : Coord [], ∑ v : Coord [], ∑ _ : Coord [],
    (entry w.val ij.2 u - entry w.val ij.1 v + ε) at positive
  simpa [entry_eq, Coord] using positive

end
end AlpogeBuckmaster.Translation.CellMesh
