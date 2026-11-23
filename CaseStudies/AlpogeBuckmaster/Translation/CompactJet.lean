import Translation.JetMesh
import Translation.JetCellSelection
import Translation.JetIndices
import Certificate.CompactJet

namespace AlpogeBuckmaster.Translation.JetSpline
open NumericalCertificates RealNode Breakdown.CertCell.GivenShape
noncomputable section

def compact_mesh (t x : Axis) (cut : Fin t.cells) (w : (compactTail t x cut).witness) :
    (mesh t x).witness :=
  ⟨w.val,fun xs h => ((Region.inter_mem _ _ _ _).mp (w.property xs h)).1⟩

/-- Every coefficient tested at all positive slacks vanishes. -/
theorem zeroBlock_zero (v : Tensor (Vec m)) (start : ℕ) (i : Fin n)
    (h : ∀ ε : ℝ, 0 < ε → 0 < (zeroBlock start (.here : Slot [Vec m,R0] _) (.next .here)).eval
      (.cons v (.cons (fun _ => ε) .nil)) (vecCoord i)) :
    vectorEntry v (start+i.val) = 0 := by
  by_cases bound : start+i.val < m
  · let j : Fin m := ⟨start+i.val,bound⟩
    have pass (ε : ℝ) (pos : 0 < ε) := h ε pos
    change ∀ ε : ℝ, 0 < ε → 0 < ∑ a : Coord [m], ∑ _ : Coord [],
      ((if ((a 0).val : ℤ)-((start : ℤ)+i.val)=0 then 1 else 0 : ℤ) : ℝ) *
        (ε-Real.sqrt ((v a)^2)) at pass
    have single (a : ℝ) : (∑ _ : Coord [], a) = a := by simp [Coord]
    simp only [single, Real.sqrt_sq_eq_abs, ← Nat.cast_add] at pass
    by_contra nz
    have vn : v (vecCoord j) ≠ 0 := by simpa only [vectorEntry, dite_eq_left bound, j] using nz
    have hpos := pass |v (vecCoord j)| (abs_pos.mpr vn)
    have pick := sum_delta_vector_fin (fun a => |v (vecCoord j)| - |v a|) j
    rw [show (∑ a : Coord [m], ((if ((a 0).val : ℤ)-(↑(start+i.val) : ℤ)=0 then 1 else 0 : ℤ) : ℝ) *
      (|v (vecCoord j)| - |v a|)) = _ from pick] at hpos
    simp at hpos
  · simp [vectorEntry,bound]

private theorem compact_entries (t x : Axis) (cut : Fin t.cells) (w : (compactTail t x cut).witness) :
    let header := t.cells+1+(x.cells+1)
    let stride := 2*x.width
    (∀ i : Fin ((t.cells+1-cut.val)*t.depth*stride),
      vectorEntry w.val (header+cut.val*t.depth*stride+i.val) = 0) ∧
    (∀ i : Fin ((t.cells-cut.val)*t.bubbles*stride),
      vectorEntry w.val (header+(t.nodes+cut.val*t.bubbles)*stride+i.val) = 0) := by
  intro header stride
  have checks (ε : ℝ) (h : 0 < ε) := ((Region.inter_mem _ _ _ _).mp (w.property
    (.cons (fun _ => ε) .nil) (by unfold Region.Mem; exact ⟨fun _ => h,trivial⟩))).2
  constructor
  · intro i
    apply zeroBlock_zero; intro ε h; exact (checks ε h).1 (vecCoord i)
  · intro i
    apply zeroBlock_zero; intro ε h; exact (checks ε h).2.1 (vecCoord i)

private theorem flatten_lt {a b i j : ℕ} (hi : i<a) (hj : j<b) : i*b+j < a*b := by
  calc
    i*b+j < i*b+b := Nat.add_lt_add_left hj _
    _ = (i+1)*b := (Nat.succ_mul _ _).symm
    _ ≤ a*b := Nat.mul_le_mul_right _ hi

private theorem packed_tail_zero (v : Tensor (Vec m)) (header before cut count orders width : ℕ)
    (zeros : ∀ a : Fin ((count-cut)*orders*(2*width)),
      vectorEntry v (header+(before+cut*orders)*(2*width)+a.val) = 0)
    (k : Fin count) (p : Fin orders) (q : Fin width) (b : Fin 2) (tail : cut ≤ k.val) :
    vectorEntry v (header+2*((before+k.val*orders+p.val)*width+q.val)+b.val) = 0 := by
  let row := (k.val-cut)*orders+p.val
  let offset := row*(2*width)+(2*q.val+b.val)
  have range : offset < (count-cut)*orders*(2*width) := by
    apply flatten_lt
    · apply flatten_lt _ p.isLt
      have := k.isLt; omega
    · rw [Nat.mul_comm 2 q.val,Nat.mul_comm 2 width]
      exact flatten_lt q.isLt b.isLt
  have eq := zeros ⟨offset,range⟩
  convert eq using 2
  dsimp [offset,row]
  have split : cut+(k.val-cut)=k.val := Nat.add_sub_of_le tail
  calc
    _ = header+2*((before+(cut+(k.val-cut))*orders+p.val)*width+q.val)+b.val := by rw [split]
    _ = _ := by ring

private def rowIndex {a : Axis} : a.Dof → ℕ
  | .inl (k,_) => k.val
  | .inr (k,_) => k.val

private theorem tail_coef (t x : Axis) (cut : Fin t.cells) (w : (compactTail t x cut).witness)
    (p : t.Dof) (q : x.Dof)
    (tail : cut.val ≤ rowIndex p) :
    (decode t x w.val).coef (t.paperDof p) (x.paperDof q) = 0 := by
  obtain ⟨hn,hb⟩ := compact_entries t x cut w
  simp only [decode,index_paperDof]
  rcases p with ⟨k,r⟩ | ⟨k,r⟩
  · rw [address_node]
    have z := packed_tail_zero w.val (t.cells+1+(x.cells+1)) 0 cut.val (t.cells+1)
      t.depth x.width (by simpa only [Nat.zero_add] using hn) k r (x.address q)
    apply Complex.ext
    · simpa only [Nat.zero_add,Nat.add_zero,Fin.val_zero,Complex.zero_re] using z 0 tail
    · simpa only [Nat.zero_add,Fin.val_one,Complex.zero_im] using z 1 tail
  · rw [address_bubble]
    have z := packed_tail_zero w.val (t.cells+1+(x.cells+1)) t.nodes cut.val t.cells
      t.bubbles x.width hb k r (x.address q)
    apply Complex.ext
    · simpa only [Nat.add_zero,Fin.val_zero,Complex.zero_re] using z 0 tail
    · exact z 1 tail

set_option maxHeartbeats 1200000 in
/-- A single witness gives a radial knot strictly below one and a zero
polynomial on every paper cell starting at or beyond that knot. This includes
the authors' natural indices outside the stored grid. -/
theorem compact_support (t x : Axis) (cut : Fin t.cells) (w : (compactTail t x cut).witness) :
    let H := decode t x w.val
    let e := H.tAxis.breaks.getD cut.val 0
    e ∈ H.toSpline.mesh.tBreaks ∧ e < 1 ∧ H.toSpline.VanishesFrom e := by
  intro H e
  have ht := (decoded_axes t x (compact_mesh t x cut w)).1
  let grid (k : Fin (t.cells+1)) := vectorEntry w.val (0+k.val)
  have mono : StrictMono grid := List.pairwise_ofFn.mp ht.sorted
  have knot (k : Fin (t.cells+1)) : H.tAxis.breaks.getD k.val 0 = grid k := by
    exact axis_knot t w.val 0 k
  have last : grid (Fin.last t.cells) = 1 := by
    have h := ht.last
    change (List.ofFn grid).getLast? = some 1 at h
    simpa only [List.ofFn_succ_last,List.getLast?_append,List.getLast?_singleton,Option.some_or,
      Option.some.injEq] using h
  have edge : e = grid cut.castSucc := knot cut.castSucc
  refine ⟨?_,?_,?_⟩
  · change e ∈ List.ofFn grid
    exact List.mem_ofFn.mpr ⟨cut.castSucc,edge.symm⟩
  · exact edge ▸ last ▸ mono (show cut.castSucc < Fin.last t.cells from cut.isLt)
  · intro i j test
    have beyond : cut.val ≤ i := by
      by_contra! before
      let h : Fin (t.cells+1) := ⟨i,by have := cut.isLt; omega⟩
      have atI : H.tAxis.breaks.getD i 1 = grid h := by
        change (List.ofFn grid).getD i 1 = _
        rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using h.isLt),List.getElem_ofFn]
      exact (mono (show h < cut.castSucc from before)).not_ge (edge ▸ atI ▸ test)
    change (∑ p ∈ H.tAxis.dofs, ∑ q ∈ H.xAxis.dofs, _) = 0
    have rows (f : JetDof → MvPolynomial (Fin 2) ℂ) :
        (∑ p ∈ H.tAxis.dofs, f p) = ∑ p : t.Dof, f (t.paperDof p) := sum_paperDof t w.val 0 f
    have cols (f : JetDof → MvPolynomial (Fin 2) ℂ) :
        (∑ q ∈ H.xAxis.dofs, f q) = ∑ q : x.Dof, f (x.paperDof q) := sum_paperDof x w.val (t.cells+1) f
    rw [rows]
    apply Finset.sum_eq_zero
    intro p _
    rw [cols]
    apply Finset.sum_eq_zero
    intro q _
    by_cases late : cut.val ≤ rowIndex p
    · have z : H.coef (t.paperDof p) (x.paperDof q) = 0 := tail_coef t x cut w p q late
      simp [z]
    · have early : H.tAxis.dofPoly i (t.paperDof p) = 0 := by
        rcases p with ⟨k,s⟩ | ⟨k,s⟩
        · change ¬ cut.val ≤ k.val at late
          simp [Axis.paperDof,JetAxis.dofPoly,show k.val ≠ i by omega,show k.val ≠ i+1 by omega]
        · change ¬ cut.val ≤ k.val at late
          simp [Axis.paperDof,JetAxis.dofPoly,show k.val ≠ i by omega]
      simp [early,embedFirst]

end
end AlpogeBuckmaster.Translation.JetSpline
