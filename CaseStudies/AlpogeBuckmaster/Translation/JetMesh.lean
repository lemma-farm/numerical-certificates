import Translation.JetSplineData
import Auxiliary.RadialTables

namespace AlpogeBuckmaster.Translation.JetSpline
open NumericalCertificates RealNode Breakdown.CertCell.GivenShape
noncomputable section

private abbrev knot (w : Tensor (Vec n)) (o : ℕ) (a : Axis) : Tensor (Vec (a.cells+1)) :=
  (ShiftEnclosure.slice (.here : Slot [Vec n] _) o).eval (.cons w .nil)

private def gate (i j : ℤ) : ℝ := ((if i-j=0 then 1 else 0 : ℤ) : ℝ)

private theorem pick (j : Fin m) (f : Coord [m] → ℝ) :
    (∑ u : Coord [m], gate (u 0).val j.val * f u) = f (vecCoord j) := by
  rw [sumVector]
  change (∑ i : Fin m, gate i.val j.val * f (vecCoord i)) = _
  have sel (i : Fin m) : gate i.val j.val = if i=j then 1 else 0 := by
    by_cases h : i=j <;> simp [gate,sub_eq_zero,h,Fin.ext_iff.symm]
  simp [sel,ite_mul]

private theorem gap_pos (v : Tensor (Vec (m+1))) (i : Fin m)
    (h : 0 < ∑ u : Coord [m+1], (gate (u 0).val ((i.val : ℤ)+1)-gate (u 0).val i.val)*v u) :
    v (vecCoord i.castSucc) < v (vecCoord i.succ) := by
  have hs : (i.val : ℤ)+1 = (i.succ.val : ℤ) := by simp
  rw [hs] at h
  change 0 < ∑ u : Coord [m+1], (gate (u 0).val i.succ.val-gate (u 0).val i.castSucc.val)*v u at h
  simpa only [sub_mul,Finset.sum_sub_distrib,pick,sub_pos] using h

private theorem endpoint_eq (v : Tensor (Vec m)) (j : Fin m) (a : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → 0 < ∑ u : Coord [m], ∑ _ : Coord [],
      gate (u 0).val j.val * (ε-Real.sqrt ((v u-a)^2))) : v (vecCoord j)=a := by
  by_contra ne
  have e := h _ (abs_pos.mpr (sub_ne_zero.mpr ne))
  simp only [Real.sqrt_sq_eq_abs] at e
  have sum (f : Coord [m] → ℝ) :
      (∑ u : Coord [m], ∑ _ : Coord [], gate (u 0).val j.val * f u) = f (vecCoord j) := by
    simpa [Coord] using pick j f
  rw [sum] at e
  simp at e

private theorem decodeAxis (a : Axis) (w : Tensor (Vec n)) (offset : ℕ)
    (fits : offset+(a.cells+1) ≤ n) (lo hi : ℝ)
    (sorted : StrictMono fun i : Fin (a.cells+1) => knot w offset a (vecCoord i))
    (first : knot w offset a (vecCoord 0)=lo) (last : knot w offset a (vecCoord (Fin.last a.cells))=hi) :
    IsJetAxis (a.decode w offset) lo hi := by
  let k (i : Fin (a.cells+1)) := knot w offset a (vecCoord i)
  have breaks : (a.decode w offset).breaks = List.ofFn k := by
    apply congrArg List.ofFn
    funext i
    exact (ShiftEnclosure.slice_packedEntry (.here : Slot [Vec n] _) (.cons w .nil) offset fits i).symm
  constructor
  · rw [breaks]; exact List.pairwise_ofFn.mpr sorted
  · rw [breaks,List.ofFn_succ]; exact congrArg some first
  · rw [breaks,List.ofFn_succ_last]
    simpa only [List.getLast?_append,List.getLast?_singleton,Option.some_or] using congrArg some last
  · exact Nat.le_add_left 1 a.order

/-- Every mesh witness gives the two ordered physical axes required by the paper.
Endpoint equalities follow by testing all positive slacks. -/
theorem decoded_axes (t x : Axis) (w : (mesh t x).witness) :
    IsJetAxis (decode t x w.val).tAxis 0 1 ∧ IsJetAxis (decode t x w.val).xAxis (-1) 1 := by
  let kt := knot w.val 0 t
  let kx := knot w.val (t.cells+1) x
  let o : Coord [] := fun i => Fin.elim0 i
  have pass (ε : ℝ) (he : 0 < ε) : (mesh t x).conclusion.Mem w.val (.cons (fun _ => ε) .nil) :=
    w.property _ ⟨fun _ => he,trivial⟩
  have ok := pass 1 zero_lt_one
  have tg : StrictMono (fun i : Fin (t.cells+1) => kt (vecCoord i)) :=
    Fin.strictMono_iff_lt_succ.mpr (fun i => gap_pos kt i (ok.1 (vecCoord i)))
  have xg : StrictMono (fun i : Fin (x.cells+1) => kx (vecCoord i)) :=
    Fin.strictMono_iff_lt_succ.mpr (fun i => gap_pos kx i (ok.2.1 (vecCoord i)))
  have tw : 0+(t.cells+1) ≤ (t.cells+1)+(x.cells+1)+2*t.width*x.width := by omega
  have xw : (t.cells+1)+(x.cells+1) ≤ (t.cells+1)+(x.cells+1)+2*t.width*x.width := by omega
  refine ⟨decodeAxis t w.val 0 tw 0 1 tg ?_ ?_,decodeAxis x w.val (t.cells+1) xw (-1) 1 xg ?_ ?_⟩
  · exact endpoint_eq kt 0 0 (fun ε he => (pass ε he).2.2.1 o)
  · exact endpoint_eq kt (Fin.last _) 1 (fun ε he => (pass ε he).2.2.2.1 o)
  · exact endpoint_eq kx 0 (-1) (fun ε he => (pass ε he).2.2.2.2.1 o)
  · exact endpoint_eq kx (Fin.last _) 1 (fun ε he => (pass ε he).2.2.2.2.2.1 o)

theorem decoded_class (t x : Axis) (w : (mesh t x).witness) (a b : ℕ)
    (ha : a ≤ t.order) (hb : b ≤ x.order) : IsJetClass a b (decode t x w.val) :=
  ⟨(decoded_axes t x w).1,(decoded_axes t x w).2,Nat.succ_le_succ ha,Nat.succ_le_succ hb⟩

set_option maxHeartbeats 1400000 in
/-- The first reflection residual forces the height knot list to be its
negated reversal. The middle knot, when present, is consequently zero. -/
theorem symmetric_axis (t x : Axis) (w : Tensor (Data t x)) (odd conj : Bool)
    (pass : ∀ ε : ℝ, 0 < ε → ∀ u,
      0 < ((reflection t x odd conj).eval (.cons w (.cons (fun _ => ε) .nil))).get .here u) :
    IsSymmetricAxis (decode t x w).xAxis := by
  let v := knot w (t.cells+1) x
  let k (i : Fin (x.cells+1)) := v (vecCoord i)
  let diff (u : Coord [x.cells+1]) :=
    ∑ z : Coord [x.cells+1], (gate (z 0).val (u 0).val +
      gate (z 0).val ((x.cells : ℤ)-(u 0).val)) * v z
  have margin (i : Fin (x.cells+1)) (ε : ℝ) (he : 0 < ε) : 0 < ε-|diff (vecCoord i)| := by
    have h := pass ε he (vecCoord i)
    change 0 < ∑ u : Coord [x.cells+1], ∑ _ : Coord [],
      (ε-Real.sqrt ((diff u)^2))*gate i.val (u 0).val at h
    rw [sumVector] at h
    have sel (a : Fin (x.cells+1)) : gate i.val a.val = if i=a then 1 else 0 := by
      by_cases e : i=a <;> simp [gate,sub_eq_zero,e,Fin.ext_iff.symm]
    change 0 < ∑ a : Fin (x.cells+1), ∑ _ : Coord [],
      (ε-Real.sqrt ((diff (vecCoord a))^2))*gate i.val a.val at h
    simpa [sel,Coord,Real.sqrt_sq_eq_abs,mul_ite] using h
  have opposite (i : Fin (x.cells+1)) : k i + k i.rev = 0 := by
    have zero : diff (vecCoord i) = 0 := by
      by_contra h
      simpa using margin i _ (abs_pos.mpr h)
    change (∑ z : Coord [x.cells+1], (gate (z 0).val i.val +
      gate (z 0).val ((x.cells : ℤ)-i.val))*v z) = 0 at zero
    have rev : (x.cells : ℤ)-i.val = (i.rev.val : ℤ) := by
      rw [Fin.val_rev]; omega
    simpa only [rev,add_mul,Finset.sum_add_distrib,pick] using zero
  have fits : t.cells+1+(x.cells+1) ≤ (Data t x).shape.head! := Nat.le_add_right _ _
  have breaks : (decode t x w).xAxis.breaks = List.ofFn k := by
    apply congrArg List.ofFn
    funext i
    exact (ShiftEnclosure.slice_packedEntry (.here : Slot [Data t x] _) (.cons w .nil) _ fits i).symm
  unfold IsSymmetricAxis
  rw [breaks]
  apply List.ext_getElem (by simp)
  intro j _ hj
  let i : Fin (x.cells+1) := ⟨j,by simpa using hj⟩
  simp only [List.getElem_reverse,List.getElem_map,List.length_map,List.length_ofFn,List.getElem_ofFn]
  have hjrev : (⟨x.cells+1-1-j,by omega⟩ : Fin (x.cells+1)) = i.rev := by
    apply Fin.ext
    simp [Fin.val_rev,i]
  rw [hjrev]
  change -k i.rev = k i
  linarith [opposite i]

end
end AlpogeBuckmaster.Translation.JetSpline
