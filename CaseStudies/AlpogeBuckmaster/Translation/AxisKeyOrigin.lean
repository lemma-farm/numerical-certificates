import Translation.AxisKeyDerivatives

namespace AlpogeBuckmaster.Translation.ProfileKey
open NumericalCertificates RealNode Polynomial
open private origin axisOffset from Certificate.ProfileKey
noncomputable section

private def originPolynomial (s : Layout) (d : ℕ) (w : Tensor (AxisData s d)) :
    Polynomial ℝ :=
  ∑ i : Fin (d+1), monomial i.val (ShiftEnclosure.packedEntry w (axisOffset s+3) i.val)

private theorem scalar_sum {M : Type*} [AddCommMonoid M] (f : Coord [] → M) :
    ∑ i, f i = f (fun i => Fin.elim0 i) := by
  simp [Coord]
  congr

private theorem packedEntry_reindex (w : Tensor (Vec n)) {a i b j : ℕ} (h : a+i = b+j) :
    ShiftEnclosure.packedEntry w a i = ShiftEnclosure.packedEntry w b j := by
  simp only [ShiftEnclosure.packedEntry, h]

private theorem clippedCoord (whole : Bool) (t e : ℝ) :
    (if whole then t else (t+e-Real.sqrt ((t-e)^2))/2) = (if whole then t else min t e) := by
  cases whole
  · simp only [Bool.false_eq_true, ↓reduceIte, Real.sqrt_sq_eq_abs]
    rcases le_total t e with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
      ring
  · rfl

set_option maxHeartbeats 450000 in
/-- Decode the actual origin evaluator on the axis coefficient and polynomial
packed together with the stream and swirl tables. -/
private theorem origin_formula (s : Layout) (d : ℕ) (whole : Bool) (w : Tensor (AxisData s d))
    (t : ℝ) (hw : whole = true → ShiftEnclosure.packedEntry w (axisOffset s) 2 = 1)
    (ht : t ≤ 1) :
    let read := ShiftEnclosure.packedEntry w (axisOffset s)
    let e := read 2
    let Q := originPolynomial s d w
    let v := min t e
    (origin s d whole).eval (.cons w (.cons (fun _ => t) .nil)) =
      .cons (fun _ => ⟨read 0, read 1⟩)
        (.cons (fun _ => (ProfileField.originShape whole e Q).eval t)
          (.cons (fun _ => if whole then Q.eval t + t * Q.derivative.eval t
            else 3*(v-e)^2*Q.eval v + (v-e)^3*Q.derivative.eval v) .nil)) := by
  intro read e Q v
  let data : Tuple Tensor [AxisData s d] := .cons w .nil
  let width := (AxisData s d).shape.head!
  let a := axisOffset s
  let value (i : ℕ) := (ShiftEnclosure.readAt (.here : Slot [AxisData s d] _) (a+i)).eval data
  have hRead (i : ℕ) (o : Coord []) : value i o = read i := by
    rw [show value i o = ShiftEnclosure.packedEntry w 0 (a+i) from
      ShiftEnclosure.readAt_eval _ _ data o]
    exact packedEntry_reindex w (Nat.zero_add _)
  let cs : Tensor (Vec (d+1)) :=
    (ShiftEnclosure.slice (.here : Slot [AxisData s d] _) (a+3)).eval data
  have hCS (i : Fin (d+1)) : cs (vecCoord i) = ShiftEnclosure.packedEntry w (a+3) i.val :=
    ShiftEnclosure.slice_packedEntry _ data _ (show (a+3)+(d+1) ≤ width from le_rfl) i
  let c0 := (ShiftEnclosure.readAt (.here : Slot [Vec (d+1)] _) 0).eval (.cons cs .nil)
  have hQ0 (o : Coord []) : c0 o = Q.eval 0 := by
    rw [show c0 o = ShiftEnclosure.packedEntry cs 0 0 from
      ShiftEnclosure.readAt_eval _ _ (.cons cs .nil) o]
    simp only [ShiftEnclosure.packedEntry, Nat.zero_add, dite_eq_left (Nat.zero_lt_succ d)]
    change cs (vecCoord (0 : Fin (d+1))) = Q.eval 0
    rw [hCS]
    simp only [Q, originPolynomial, eval_finsetSum, eval_monomial]
    rw [Finset.sum_eq_single (0 : Fin (d+1))]
    · simp [a]
    · intro i _ hi
      have h : i.val ≠ 0 := by
        intro h
        exact hi (Fin.ext h)
      rw [zero_pow h, mul_zero]
    · simp
  let u (_ : Coord []) := ∑ _ : Coord [], ∑ j : Coord [],
    if whole then t else (t + value 2 j - Real.sqrt ((t-value 2 j)^2))/2
  let U := if whole then t else v
  have hU (o : Coord []) : u o = U := by
    simpa only [u, scalar_sum, hRead] using clippedCoord whole t e
  let q (_ : Coord []) := ∑ j : Coord [d+1], ∑ o : Coord [],
    cs j * (u o)^((j 0).val)
  have hQ (o : Coord []) : q o = Q.eval U := by
    simp only [q, scalar_sum, hU, sumVector, hCS, Q, originPolynomial,
      eval_finsetSum, eval_monomial]
    rfl
  let dq (_ : Coord []) := ∑ j : Coord [d+1], ∑ o : Coord [],
    cs j * (((j 0).val : ℤ) : ℝ) * (u o)^(((j 0).val : ℤ)-1).toNat
  have hDQ (o : Coord []) : dq o = Q.derivative.eval U := by
    simp only [dq, scalar_sum, hU, sumVector, Int.cast_natCast, Q, originPolynomial,
      derivative_sum, eval_finsetSum, derivative_monomial, eval_monomial]
    apply Finset.sum_congr rfl
    intro i _
    have exp : ((i.val : ℤ)-1).toNat = i.val - 1 := by omega
    change cs (vecCoord i) * (i.val : ℝ) * U^((i.val : ℤ)-1).toNat = _
    rw [hCS, exp]
  rw [ProfileField.originShape_eval whole e t Q hw ht]
  let raw (branch : Bool) : Tuple Tensor [C0,R0,R0] :=
    .cons (fun _ => ∑ j : Coord [], ∑ k : Coord [], (⟨value 0 j, value 1 k⟩ : ℂ))
      (.cons (fun _ => ∑ x : Coord [], ∑ j : Coord [], ∑ y : Coord [], ∑ z : Coord [],
        if branch then 1 + u x * q y else 1 + (value 2 j)^3 * c0 z + (u x-value 2 j)^3 * q y)
      (.cons (fun _ => ∑ x : Coord [], ∑ j : Coord [], ∑ y : Coord [], ∑ z : Coord [],
        if branch then q y + u x * dq z else 3*(u x-value 2 j)^2*q y+(u x-value 2 j)^3*dq z) .nil))
  have out : (origin s d whole).eval (.cons w (.cons (fun _ => t) .nil)) = raw whole := by
    cases whole <;> rfl
  rw [out]
  simp only [raw, scalar_sum, hRead, hU, hQ, hDQ, hQ0]
  cases whole <;> rfl

theorem origin_outputs (s : Layout) (d : ℕ) (whole : Bool) (w : Tensor (AxisData s d))
    (t : ℝ) (hw : whole = true → ShiftEnclosure.packedEntry w (axisOffset s) 2 = 1) (ht : t < 1) :
    let read := ShiftEnclosure.packedEntry w (axisOffset s)
    let e := read 2
    let Q := originPolynomial s d w
    (origin s d whole).eval (.cons w (.cons (fun _ => t) .nil)) =
      .cons (fun _ => ⟨read 0, read 1⟩)
        (.cons (fun _ => (ProfileField.originShape whole e Q).eval t)
          (.cons (fun _ => deriv (ProfileField.originShape whole e Q).eval t) .nil)) := by
  intro read e Q
  rw [origin_formula s d whole w t hw ht.le, (ProfileField.originShape_hasDerivAt whole e t Q hw ht).deriv]

end
end AlpogeBuckmaster.Translation.ProfileKey

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode Polynomial ProfileKey ShiftEnclosure Breakdown.CertCell.GivenShape
open private origin axisOffset from Certificate.ProfileKey
noncomputable section

set_option maxHeartbeats 350000 in
/-- The tail on an axis representative is gathered from the common origin
profile, while its axis coefficient stays with the representative. -/
private theorem axis_origin_data (c : Chart) (pre post : List Member) (g : MeshLayout)
    (high : ℕ) (l j : ℤ) (ht : 2 ≤ g.radialT.order) (hx : 2 ≤ g.radialX.order)
    (w : (certificate c (pre++Member.axis g high l j ht hx::post)).witness) :
    let rep := Member.axis g high l j ht hx
    let rs := pre++rep::post
    let v : Tensor (AxisData (layout c g) c.originDegree) := memberData c pre rep post w.val
    let J := (givenJets c rs w.val).data rep.paperKey
    let s := layout c g
    let a := axisOffset s
    (⟨packedEntry v a 0, packedEntry v a 1⟩ : ℂ) = J.axisCoef ∧
      packedEntry v a 2 = originEdge c rs w.val ∧
      originPolynomial s c.originDegree v = originCoefficients c rs w.val := by
  intro rep rs v J s a
  have axisTail : a + 2 = header c + rep.width := by
    change (header c + (JetSpline.Data g.radialT g.radialX).shape.head! +
      (JetSpline.Data g.polarT g.polarX).shape.head!) + 2 =
      header c + ((JetSpline.Data g.radialT g.radialX).shape.head! +
        (JetSpline.Data g.polarT g.polarX).shape.head! + 2)
    omega
  have tailEntry (i : ℕ) (hi : i < c.originDegree+2) :
      packedEntry v (a+2) i = packedEntry w.val (header c) i := by
    have hn : a+2+i < axisOffset (layout c g)+3+(c.originDegree+1) := by
      change a+2+i < a+3+(c.originDegree+1)
      omega
    let k : Fin (rep.localSize c) := ⟨a+2+i, hn⟩
    have atIndex : sourceIndex c rep (common c+(pre.map Member.width).sum) k.val = header c+i := by
      change sourceIndex c rep _ (a+2+i) = _
      simp only [sourceIndex, axisTail, show ¬ header c + rep.width + i < header c by omega,
        show ¬ header c + rep.width + i < header c + rep.width by omega, ite_false]
      omega
    have existsEntry := sourceIndex_lt c pre rep post k
    rw [atIndex] at existsEntry
    have hf : header c+i < common c + ((pre++Member.axis g high l j ht hx::post).map Member.width).sum :=
      existsEntry
    rw [packedEntry, dite_eq_left hn, packedEntry, dite_eq_left hf]
    change memberData c pre rep post w.val (vecCoord k) = _
    simpa only [atIndex] using memberData_entry c pre rep post w.val k
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [J]
    rw [givenJets_at]
    rfl
  · exact (packedEntry_reindex v (Nat.add_zero _).symm).trans
      ((tailEntry 0 (by omega)).trans (packedEntry_reindex w.val (by simp)))
  · simp only [originPolynomial, originCoefficients]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    have b := i.isLt
    exact (packedEntry_reindex v (by change a+3+i.val = a+2+(1+i.val); omega)).trans
      ((tailEntry (1+i.val) (by omega)).trans (packedEntry_reindex w.val (by omega)))

/-- The three origin outputs of the actual axis evaluator use the field's
decoded origin profile and the stream representative's axis coefficient. -/
theorem axis_origin_member (c : Chart) (pre post : List Member) (g : MeshLayout)
    (high : ℕ) (l j : ℤ) (ht : 2 ≤ g.radialT.order) (hx : 2 ≤ g.radialX.order)
    (w : (certificate c (pre++Member.axis g high l j ht hx::post)).witness)
    (t : ℝ) (ht' : t < 1) :
    let rep := Member.axis g high l j ht hx
    let rs := pre++rep::post
    let v : Tensor (AxisData (layout c g) c.originDegree) := memberData c pre rep post w.val
    let A := ((givenJets c rs w.val).data rep.paperKey).toAmp
    let P := shapeParams c rs w.val
    (origin (layout c g) c.originDegree c.wholeOrigin).eval (.cons v (.cons (fun _ => t) .nil)) =
      .cons (fun _ => A.axisCoef) (.cons (fun _ => P.origin.eval t)
        (.cons (fun _ => deriv P.origin.eval t) .nil)) := by
  intro rep rs v A P
  obtain ⟨hA, he, hQ⟩ := axis_origin_data c pre post g high l j ht hx w
  change (⟨packedEntry v (axisOffset (layout c g)) 0, packedEntry v (axisOffset (layout c g)) 1⟩ : ℂ) = A.axisCoef at hA
  change packedEntry v (axisOffset (layout c g)) 2 = originEdge c rs w.val at he
  change originPolynomial (layout c g) c.originDegree v = originCoefficients c rs w.val at hQ
  have hw (h : c.wholeOrigin = true) : packedEntry v (axisOffset (layout c g)) 2 = 1 :=
    he.trans ((origin_edge_checks c rs w).2.2 h)
  rw [origin_outputs _ _ _ v t hw ht']
  dsimp only
  rw [hA, he, hQ]
  rfl

end
end AlpogeBuckmaster.Translation.ProfileField
