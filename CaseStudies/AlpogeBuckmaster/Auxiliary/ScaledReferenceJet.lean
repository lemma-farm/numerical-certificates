import Auxiliary.ScaledReferenceMargins
import Translation.ScaledJet
import Translation.JetCoefficients
import Auxiliary.JetTables

namespace AlpogeBuckmaster.Translation.ScaledReference
open NumericalCertificates RealNode JetSpline Breakdown.CertCell.GivenShape
noncomputable section

def sliceValues (w : Tensor (Vec m)) (offset : ℕ) : Tensor (Vec n) :=
  (ShiftEnclosure.slice (.here : Slot [Vec m] _) offset).eval (.cons w .nil)

def knotTable (a : Axis) (w : Tensor (Vec m)) (offset : ℕ) : Tensor (Vec (a.cells+1)) :=
  (knots a offset (.here : Slot [Vec m] _)).eval (.cons w .nil)

def coefficientTable (t x : Axis) (w : Tensor (JetSpline.Data t x)) : Tensor (ScaledJet.Coefficients t x) :=
  (coefficients t x (.here : Slot [JetSpline.Data t x] _)).eval (.cons w .nil)

def scaledAxis (a : Axis) (J : JetAxis) (e : Tensor (Vec m)) (offset : ℕ) : ScaledJetAxis :=
  ⟨J.breaks,J.depth,J.bubbleCount,
    List.ofFn (sliceValues e (n:=a.cells+1) offset ∘ vecCoord),
    List.ofFn (sliceValues e (n:=a.bubbles) (offset+a.cells+1) ∘ vecCoord)⟩

def scaledSpline (t x : Axis) (j : Tensor (JetSpline.Data t x)) (e : Tensor (Extras t x)) : ScaledJetSpline :=
  let J := JetSpline.decode t x j
  ⟨scaledAxis t J.tAxis e 0, scaledAxis x J.xAxis e (AxisWidth t), J.coef⟩

theorem scaledSpline_valueSets (t x : Axis) (j : Tensor (JetSpline.Data t x)) (e : Tensor (Extras t x)) :
    (scaledSpline t x j e).coefValues = JetSpline.decode t x j := rfl

private theorem vec_eta (u : Coord [n]) : vecCoord (u 0) = u := by
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

private theorem pair_eta (u : Coord [m,n]) : pairCoord (u 0) (u 1) = u := by
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i

private theorem getD_ofFn (v : Tensor (Vec n)) (i : Fin n) (d : ℝ) :
    (List.ofFn (v ∘ vecCoord)).getD i.val d = v (vecCoord i) := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt), List.getElem_ofFn]
  rfl

private theorem axis_knots (a : Axis) (w : Tensor (Vec m)) (offset : ℕ) :
    (a.decode w offset).breaks = List.ofFn (knotTable a w offset ∘ vecCoord) := by
  apply congrArg List.ofFn
  funext i
  exact (knot_entry a offset w i).symm

private theorem scaled_axis_inputs (a : Axis) (w : Tensor (Vec m)) (off : ℕ) (e : Tensor (Vec n)) (idx : ℕ) :
    let A := scaledAxis a (a.decode w off) e idx
    ScaledJet.knotValues a A = knotTable a w off ∧
    ScaledJet.scaleValues a A = sliceValues e idx ∧
    ScaledJet.bubbleValues a A = sliceValues e (idx+a.cells+1) := by
  intro A
  constructor
  · funext u
    change Coord [a.cells+1] at u
    change (a.decode w off).breaks.getD (u 0).val 0 = _
    rw [axis_knots]
    exact (getD_ofFn (knotTable a w off) (u 0) 0).trans (congrArg (knotTable a w off) (vec_eta u))
  constructor
  · funext u
    change Coord [a.cells+1] at u
    change (List.ofFn (sliceValues e idx ∘ vecCoord)).getD (u 0).val 1 = _
    exact (getD_ofFn (sliceValues e idx) (u 0) 1).trans (congrArg (sliceValues e idx) (vec_eta u))
  · funext u
    change Coord [a.bubbles] at u
    change (List.ofFn (sliceValues e (idx+a.cells+1) ∘ vecCoord)).getD (u 0).val 0 = _
    exact (getD_ofFn (sliceValues e (idx+a.cells+1)) (u 0) 0).trans
      (congrArg (sliceValues e (idx+a.cells+1)) (vec_eta u))

private theorem coef_value (t x : Axis) (w : Tensor (JetSpline.Data t x)) (d : t.Dof) (e : x.Dof) :
    (JetSpline.decode t x w).coef (t.paperDof d) (x.paperDof e) =
      coefficientTable t x w (pairCoord (t.address d) (x.address e)) :=
  decode_coef_eq_table w _ _ _ _ (index_paperDof t d) (index_paperDof x e)

private theorem coefficientValues_eq (t x : Axis) (s : Tensor (JetSpline.Data t x)) (e : Tensor (Extras t x)) :
    ScaledJet.coefficientValues t x (scaledSpline t x s e) = coefficientTable t x s := by
  funext u
  change Coord [t.width,x.width] at u
  let p := t.address.symm (u 0)
  let q := x.address.symm (u 1)
  change (JetSpline.decode t x s).coef (t.paperDof p) (x.paperDof q) = _
  rw [coef_value]
  dsimp only [p,q]
  rw [t.address.apply_symm_apply (u 0), x.address.apply_symm_apply (u 1)]
  exact congrArg (coefficientTable t x s) (pair_eta u)

private theorem conversionInputs_eq (t x : Axis) (o s : Tensor (JetSpline.Data t x))
    (e : Tensor (Extras t x)) (ε : Tensor R0) :
    (conversionInputs t x).eval (.cons o (.cons s (.cons e (.cons ε .nil)))) =
      ScaledJet.inputs t x (scaledSpline t x s e) := by
  obtain ⟨tk,tl,tb⟩ := scaled_axis_inputs t s 0 e 0
  obtain ⟨xk,xl,xb⟩ := scaled_axis_inputs x s (t.cells+1) e (AxisWidth t)
  unfold ScaledJet.inputs
  change _ = Tuple.cons (ScaledJet.knotValues t (scaledAxis t (t.decode s 0) e 0))
    (.cons (ScaledJet.scaleValues t (scaledAxis t (t.decode s 0) e 0))
    (.cons (ScaledJet.bubbleValues t (scaledAxis t (t.decode s 0) e 0))
    (.cons (ScaledJet.knotValues x (scaledAxis x (x.decode s (t.cells+1)) e (AxisWidth t)))
    (.cons (ScaledJet.scaleValues x (scaledAxis x (x.decode s (t.cells+1)) e (AxisWidth t)))
    (.cons (ScaledJet.bubbleValues x (scaledAxis x (x.decode s (t.cells+1)) e (AxisWidth t)))
    (.cons (ScaledJet.coefficientValues t x (scaledSpline t x s e)) .nil))))))
  rw [tk, tl, tb, xk, xl, xb, coefficientValues_eq]
  rw [Nat.zero_add]
  rfl

def JetPass (t x : Axis) (symm : Bool) (o s : Tensor (JetSpline.Data t x)) (e : Tensor (Extras t x)) : Prop :=
  ∀ ε : ℝ, 0 < ε → (jetRegion t x symm).Mem o (.cons s (.cons e (.cons (fun _ => ε) .nil)))

theorem vector_agrees (a b : Tensor (Vec n))
    (pass : ∀ (ε : ℝ), 0 < ε → ∀ i : Fin n, 0 <
      (vectorMargin (.here : Slot [Vec n,Vec n,R0] _) (.next .here) (.next (.next .here))).eval
        (.cons a (.cons b (.cons (fun _ => ε) .nil))) (vecCoord i)) : a=b := by
  funext u
  change Coord [n] at u
  have eq (ε : ℝ) (he : 0 < ε) := pass ε he (u 0)
  have h : a (vecCoord (u 0)) = b (vecCoord (u 0)) := by
    apply real_eq_of_slack
    intro ε he
    have hp := eq ε he
    rw [vectorMargin_eval (.here : Slot [Vec n,Vec n,R0] _) (.next .here) (.next (.next .here))
      (.cons a (.cons b (.cons (fun _ => ε) .nil))) ε rfl (u 0)] at hp
    exact hp
  exact (congrArg a (vec_eta u)).symm.trans (h.trans (congrArg b (vec_eta u)))

private def convertedTable (t x : Axis) (s : Tensor (JetSpline.Data t x)) (e : Tensor (Extras t x)) :
    Tensor (ScaledJet.Coefficients t x) :=
  ((ScaledJet.convert t x).eval (ScaledJet.inputs t x (scaledSpline t x s e))).get .here

private def observedTables (t x : Axis) (o s : Tensor (JetSpline.Data t x)) (e : Tensor (Extras t x)) (ε : ℝ) :
    Tuple Tensor (Observations t x) :=
  .cons (knotTable t o 0) (.cons (knotTable x o (t.cells+1))
    (.cons (knotTable t s 0) (.cons (knotTable x s (t.cells+1))
    (.cons (sliceValues e (AxisWidth t)) (.cons (coefficientTable t x o)
    (.cons (fun _ => ε) .nil))))))

private theorem observations_eval (t x : Axis) (o s : Tensor (JetSpline.Data t x))
    (e : Tensor (Extras t x)) (ε : ℝ) :
    (observations t x).eval (.cons o (.cons s (.cons e (.cons (fun _ => ε) .nil)))) =
      observedTables t x o s e ε := rfl

private theorem singleton_eta {F : α → Type} (v : Tuple F [a]) : v = .cons (v.get .here) .nil := by
  cases v with
  | cons w tail => cases tail; rfl

private def comparedInputs (t x : Axis) (o s : Tensor (JetSpline.Data t x)) (e : Tensor (Extras t x)) (ε : ℝ) :
    Tuple Tensor (Observations t x ++ [ScaledJet.Coefficients t x]) :=
  (observedTables t x o s e ε).append (.cons (convertedTable t x s e) .nil)

private def vectorTest (a b : Tensor (Vec n)) (ε : ℝ) : Tensor (Vec n) :=
  (vectorMargin (.here : Slot [Vec n,Vec n,R0] _) (.next .here) (.next (.next .here))).eval
    (.cons a (.cons b (.cons (fun _ => ε) .nil)))

private def scaleTest (a : Tensor (Vec (n+1))) (symm : Bool) (ε : ℝ) : Tensor (Vec (n+1)) :=
  (scalesMargin (.here : Slot [Vec (n+1),R0] _) (.next .here) symm).eval
    (.cons a (.cons (fun _ => ε) .nil))

private def coefficientTest (a b : Tensor (ScaledJet.Coefficients t x)) (ε : ℝ) : Tensor (Mat t.width x.width) :=
  (coefficientMargin (.here : Slot [ScaledJet.Coefficients t x,ScaledJet.Coefficients t x,R0] _)
    (.next .here) (.next (.next .here))).eval (.cons a (.cons b (.cons (fun _ => ε) .nil)))

private def margins (t x : Axis) (symm : Bool) (o s : Tensor (JetSpline.Data t x))
    (e : Tensor (Extras t x)) (ε : ℝ) :
    Tuple Tensor [Vec (t.cells+1),Vec (x.cells+1),Vec (x.cells+1),Mat t.width x.width] :=
  .cons (vectorTest (knotTable t o 0) (knotTable t s 0) ε)
    (.cons (vectorTest (knotTable x o (t.cells+1)) (knotTable x s (t.cells+1)) ε)
    (.cons (scaleTest (sliceValues e (AxisWidth t)) symm ε)
    (.cons (coefficientTest (coefficientTable t x o) (convertedTable t x s e) ε) .nil)))

section
attribute [local irreducible] convertedTable coefficientTable knotTable sliceValues

private theorem compare_inputs_eval (t x : Axis) (symm : Bool)
    (ot st : Tensor (Vec (t.cells+1))) (ox sx scale : Tensor (Vec (x.cells+1)))
    (ordinary converted : Tensor (ScaledJet.Coefficients t x)) (ε : ℝ) :
    (compare t x symm).eval (.cons ot (.cons ox (.cons st (.cons sx (.cons scale
      (.cons ordinary (.cons (fun _ => ε) (.cons converted .nil)))))))) =
    .cons (vectorTest ot st ε) (.cons (vectorTest ox sx ε)
      (.cons (scaleTest scale symm ε) (.cons (coefficientTest ordinary converted ε) .nil))) := rfl

private theorem comparison_eval (t x : Axis) (symm : Bool) (o s : Tensor (JetSpline.Data t x))
    (e : Tensor (Extras t x)) (ε : ℝ) :
    (compare t x symm).eval (comparedInputs t x o s e ε) = margins t x symm o s e ε :=
  compare_inputs_eval t x symm (knotTable t o 0) (knotTable t s 0)
    (knotTable x o (t.cells+1)) (knotTable x s (t.cells+1)) (sliceValues e (AxisWidth t))
    (coefficientTable t x o) (convertedTable t x s e) ε

end

attribute [local irreducible] ScaledJet.convert compare observations conversionInputs Region.Mem

private theorem compare_pass (t x : Axis) (symm : Bool) (o s : Tensor (JetSpline.Data t x))
    (e : Tensor (Extras t x)) (pass : JetPass t x symm o s e) (ε : ℝ) (he : 0 < ε) :
    allPositive [[t.cells+1],[x.cells+1],[x.cells+1],[t.width,x.width]]
      ((compare t x symm).eval (comparedInputs t x o s e ε)) := by
  have result : (ScaledJet.convert t x).eval (ScaledJet.inputs t x (scaledSpline t x s e)) =
      .cons (convertedTable t x s e) .nil := singleton_eta _
  have hp := pass ε he
  unfold Region.Mem jetRegion at hp
  rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval,
    conversionInputs_eq t x o s e, observations_eval t x o s e ε, result] at hp
  exact hp

set_option maxHeartbeats 1000000 in
private theorem jet_tables (t x : Axis) (symm : Bool) (o s : Tensor (JetSpline.Data t x))
    (e : Tensor (Extras t x)) (pass : JetPass t x symm o s e) :
    knotTable t o 0 = knotTable t s 0 ∧ knotTable x o (t.cells+1) = knotTable x s (t.cells+1) ∧
    (∀ i j, coefficientTable t x o (pairCoord i j) = convertedTable t x s e (pairCoord i j)) ∧
    (symm = true → ∀ i : Fin (x.cells+1),
      sliceValues e (AxisWidth t) (vecCoord i) = sliceValues e (AxisWidth t) (vecCoord i.rev)) := by
  let converted := convertedTable t x s e
  have check (ε : ℝ) (he : 0 < ε) :
      allPositive [[t.cells+1],[x.cells+1],[x.cells+1],[t.width,x.width]] (margins t x symm o s e ε) := by
    rw [← comparison_eval]
    exact compare_pass t x symm o s e pass ε he
  refine ⟨vector_agrees (knotTable t o 0) (knotTable t s 0) (fun ε he i => (check ε he).1 (vecCoord i)),
    vector_agrees (knotTable x o (t.cells+1)) (knotTable x s (t.cells+1))
      (fun ε he i => (check ε he).2.1 (vecCoord i)), ?_, ?_⟩
  · intro i j
    apply complex_eq_of_slack
    intro ε he
    have hp := (check ε he).2.2.2.1 (pairCoord i j)
    change 0 < (coefficientMargin (.here : Slot [ScaledJet.Coefficients t x,ScaledJet.Coefficients t x,R0] _)
      (.next .here) (.next (.next .here))).eval
        (.cons (coefficientTable t x o) (.cons converted (.cons (fun _ => ε) .nil))) (pairCoord i j) at hp
    rw [coefficientMargin_eval (.here : Slot [ScaledJet.Coefficients t x,ScaledJet.Coefficients t x,R0] _)
      (.next .here) (.next (.next .here))
      (.cons (coefficientTable t x o) (.cons converted (.cons (fun _ => ε) .nil))) ε rfl i j] at hp
    exact hp
  · rintro rfl i
    apply real_eq_of_slack
    intro ε he
    have hp := (check ε he).2.2.1 (vecCoord i)
    change 0 < (scalesMargin (.here : Slot [Vec (x.cells+1),R0] _) (.next .here) true).eval
      (.cons (sliceValues e (AxisWidth t)) (.cons (fun _ => ε) .nil)) (vecCoord i) at hp
    rw [scalesMargin_eval (.here : Slot [Vec (x.cells+1),R0] _) (.next .here)
      (.cons (sliceValues e (AxisWidth t)) (.cons (fun _ => ε) .nil)) ε rfl i] at hp
    exact hp

set_option maxHeartbeats 1000000 in
theorem jet_scale_symmetry (t x : Axis) (o s : Tensor (JetSpline.Data t x)) (e : Tensor (Extras t x))
    (pass : JetPass t x true o s e) : HasSymmetricScale (scaledSpline t x s e).xAxis := by
  have entries := (jet_tables t x true o s e pass).2.2.2 rfl
  refine ⟨by simp [scaledSpline, scaledAxis, JetSpline.decode, Axis.decode], ?_⟩
  let a := fun i : Fin (x.cells+1) => sliceValues e (AxisWidth t) (vecCoord i)
  change (List.ofFn a).reverse = List.ofFn a
  apply List.ext_getElem (by simp)
  intro i _ hi
  let j : Fin (x.cells+1) := ⟨i, by simpa only [List.length_ofFn] using hi⟩
  simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
  have rev : (⟨x.cells+1-1-i, by have := j.isLt; change i < _ at this; omega⟩ : Fin (x.cells+1)) = j.rev := by
    apply Fin.ext
    simp [Fin.val_rev, j]
  rw [rev]
  exact (entries j).symm

private theorem spline_congr (A B : Breakdown.CertCell.GivenShape.JetSpline)
    (ht : A.tAxis=B.tAxis) (hx : A.xAxis=B.xAxis)
    (coef : ∀ p ∈ A.tAxis.dofs, ∀ q ∈ A.xAxis.dofs, A.coef p q = B.coef p q) : A.toSpline = B.toSpline := by
  rcases A with ⟨ta, xa, ac⟩
  rcases B with ⟨tb, xb, bc⟩
  dsimp at ht hx coef
  subst tb xb
  unfold Breakdown.CertCell.GivenShape.JetSpline.toSpline
  apply congrArg (Breakdown.CellCert.GivenFields.Spline.mk ⟨ta.breaks,xa.breaks⟩)
  funext i j
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
  dsimp only
  rw [coef p hp q hq]

/-- The finite knot and coefficient comparisons identify the full piece polynomial
in every cell. Only the supported coefficient positions enter the polynomials. -/
theorem jet_spline_eq (t x : Axis) (symm : Bool) (o s : Tensor (JetSpline.Data t x))
    (e : Tensor (Extras t x)) (pass : JetPass t x symm o s e) :
    (JetSpline.decode t x o).toSpline = (scaledSpline t x s e).toJet.toSpline := by
  obtain ⟨kt,kx,co,_⟩ := jet_tables t x symm o s e pass
  apply spline_congr
  · change t.decode o 0 = t.decode s 0
    have h := congrArg (fun k => List.ofFn (k ∘ vecCoord)) kt
    rw [← axis_knots, ← axis_knots] at h
    simp only [Axis.decode, JetAxis.mk.injEq, and_true]
    exact h
  · change x.decode o (t.cells+1) = x.decode s (t.cells+1)
    have h := congrArg (fun k => List.ofFn (k ∘ vecCoord)) kx
    rw [← axis_knots, ← axis_knots] at h
    simp only [Axis.decode, JetAxis.mk.injEq, and_true]
    exact h
  · intro p hp q hq
    obtain ⟨d,rfl⟩ := exists_paperDof t p ((index_isSome_iff t o 0 p).mpr hp)
    obtain ⟨f,rfl⟩ := exists_paperDof x q ((index_isSome_iff x o (t.cells+1) q).mpr hq)
    have ht : ScaledJet.AxisLayout t (scaledSpline t x s e).tAxis :=
      ⟨by simp [scaledSpline, scaledAxis, JetSpline.decode, Axis.decode], rfl,rfl⟩
    have hx : ScaledJet.AxisLayout x (scaledSpline t x s e).xAxis :=
      ⟨by simp [scaledSpline, scaledAxis, JetSpline.decode, Axis.decode], rfl,rfl⟩
    have entry := co (t.address d) (x.address f)
    unfold convertedTable at entry
    exact (coef_value t x o d f).trans (entry.trans (ScaledJet.convert_toJet t x _ ht hx d f))

end
end AlpogeBuckmaster.Translation.ScaledReference
