import Certificate.CompactRegion
import Translation.CompactJet
import Translation.FieldClasses

namespace AlpogeBuckmaster.Translation.JetSpline
open NumericalCertificates RealNode Breakdown.CertCell.GivenShape
noncomputable section

attribute [local irreducible] Region.Mem

private def readEntry (w : Tensor (Vec m)) (j : ℕ) : ℝ :=
  ∑ a : Coord [m], ((if ((a 0).val : ℤ)-j=0 then 1 else 0 : ℤ) : ℝ)*w a

private theorem scalar_sum (a : ℝ) : (∑ _ : Coord [], a) = a := by simp [Coord]

set_option maxHeartbeats 1200000 in
/-- Every projected compactness check uses the physical threshold in the
specified slot of the common candidate, even when two component grids differ. -/
theorem compactAt_support (t x : Axis) (cut : Fin t.cells) (offset : ℕ) (edge : Fin m)
    (fits : offset+(Data t x).shape.head! ≤ m)
    (w : (compactAt t x cut offset edge fits).witness) :
    let v := ProfileKey.block w.val offset (Data t x).shape.head!
    let S := (decode t x v).toSpline
    let e := w.val (vecCoord edge)
    e ∈ S.mesh.tBreaks ∧ e < 1 ∧ S.VanishesFrom e := by
  intro v S e
  have checks (ε : Tensor R0) (h : ∀ j, 0 < ε j) := (Region.inter_mem _ _ _ _).mp
    (w.property (.cons ε .nil) (by unfold Region.Mem; exact ⟨h,trivial⟩))
  let part : (compactTail t x cut).witness := ⟨v,by
    intro xs test
    cases xs with | cons ε xs =>
    cases xs
    unfold Region.Mem at test
    exact ProfileKey.block_pass _ _ _ _ (checks ε test.1).1⟩
  let d := readEntry w.val (offset+cut.val) - readEntry w.val edge.val
  have align : d = 0 := by
    by_contra nz
    let o : Coord [] := fun j => Fin.elim0 j
    have test := (checks (fun _ => |d|) (fun _ => abs_pos.mpr nz)).2
    unfold Region.Mem at test
    have h := test.1 o
    change 0 < ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (|d| - Real.sqrt (d^2)) at h
    simp only [scalar_sum,Real.sqrt_sq_eq_abs,sub_self,lt_self_iff_false] at h
  have same : vectorEntry w.val (offset+cut.val) = e := by
    have l : readEntry w.val (offset+cut.val) = vectorEntry w.val (offset+cut.val) := sum_delta_vector _ _
    have r : readEntry w.val edge.val = e := sum_delta_vector_fin _ edge
    simpa only [d,l,r,sub_eq_zero] using align
  have bound : cut.val < (Data t x).shape.head! := by
    change cut.val < t.cells+1+(x.cells+1)+_
    have := cut.isLt; omega
  have read : vectorEntry v cut.val = vectorEntry w.val (offset+cut.val) := by
    rw [vectorEntry,dite_eq_left bound]
    change (∑ a : Coord [m], ((if ((a 0).val : ℤ)-((offset : ℤ)+cut.val)=0 then 1 else 0 : ℤ) : ℝ) *
      w.val a) = _
    simpa only [Nat.cast_add] using sum_delta_vector w.val (offset+cut.val)
  have knot : (decode t x v).tAxis.breaks.getD cut.val 0 = e := by
    change (t.decode v 0).breaks.getD cut.val 0 = e
    have h := axis_knot t v 0 cut.castSucc
    simpa only [Fin.val_castSucc,Nat.zero_add,read,same] using h
  exact knot ▸ compact_support t x cut part

set_option maxHeartbeats 1200000 in
/-- From a single finite witness, recover the actual cutoff, vanishing
polynomials, and the physical radius inequality in `ActuatorSupportFacts`. -/
theorem withinRadius_support (t x : Axis) (cut : Fin t.cells) (offset : ℕ)
    (edge length radius : Fin m) (fits : offset+(Data t x).shape.head! ≤ m)
    (w : (withinRadius t x cut offset edge length radius fits).witness) :
    let S := (decode t x (ProfileKey.block w.val offset (Data t x).shape.head!)).toSpline
    let e := w.val (vecCoord edge)
    let L := w.val (vecCoord length)
    let H := w.val (vecCoord radius)
    e ∈ S.mesh.tBreaks ∧ e < 1 ∧ S.VanishesFrom e ∧ 0 < L ∧ L*e/(1-e) ≤ H := by
  intro S e L H
  let part : (compactAt t x cut offset edge fits).witness :=
    ⟨w.val,fun xs h => ((Region.inter_mem _ _ _ _).mp (w.property xs h)).1⟩
  obtain ⟨knot,lt,vanish⟩ := compactAt_support t x cut offset edge fits part
  have checks (ε : ℝ) (h : 0 < ε) := ((Region.inter_mem _ _ _ _).mp (w.property
    (.cons (fun _ => ε) .nil) (by unfold Region.Mem; exact ⟨fun _ => h,trivial⟩))).2
  let read (j : Fin m) := readEntry w.val j.val
  have get (j : Fin m) : read j = w.val (vecCoord j) := sum_delta_vector_fin w.val j
  let o : Coord [] := fun j => Fin.elim0 j
  have positive := checks 1 zero_lt_one
  unfold Region.Mem at positive
  have pos := positive.1 o
  change 0 < read length at pos
  have hL : 0 < L := by simpa only [get] using pos
  have hden : 0 < 1-e := sub_pos.mpr lt
  refine ⟨knot,lt,vanish,hL,(div_le_iff₀ hden).mpr ?_⟩
  apply sub_nonneg.mp
  apply (nonnegative_iff_positive_slack _).2
  intro ε he
  have margins := checks ε he
  unfold Region.Mem at margins
  have margin := margins.2.1 o
  change 0 < ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    (read radius*(1-read edge)-read length*read edge+ε) at margin
  simpa only [scalar_sum,get] using margin

end
end AlpogeBuckmaster.Translation.JetSpline
