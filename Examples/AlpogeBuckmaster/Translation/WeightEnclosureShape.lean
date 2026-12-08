import Certificate.WeightEnclosureShape
import Translation.WeightEnclosureNonnegative

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode Splines ComplexNode PlaneJoins
open Breakdown.CellCert.GivenFields Breakdown.CertCell.Instance
open MvPolynomial
noncomputable section

attribute [local irreducible] Region.Mem

private theorem pick (i : Fin n) (f : Fin n → ℂ) :
    (∑ j, f j * gate (k := .complex) i.val j.val) = f i := by
  rw [Finset.sum_eq_single i]
  · simp [gate_complex]
  · intro j _ h
    have ne : i.val ≠ j.val := fun eq => h (Fin.ext eq.symm)
    simp [gate_complex,ne]
  · simp

theorem coefficientSlot_eval (w : Slot Γ (Coeffs nt nx dt dx)) (env : Tuple Tensor Γ)
    (i : Fin nt) (j : Fin nx) (p : Fin (dt+1)) (q : Fin (dx+1)) (o : Coord []) :
    (coefficientSlot w i j p q).eval env o = env.get w (coeffCoord i j p q) := by
  change (∑ u : Coord [nt,nx,dt+1,dx+1], env.get w u *
    gate (k := .complex) i.val (u 0).val * gate (k := .complex) j.val (u 1).val *
    gate (k := .complex) p.val (u 2).val * gate (k := .complex) q.val (u 3).val) = _
  rw [sum_coeffs]
  change (∑ a : Fin nt, ∑ b : Fin nx, ∑ r : Fin (dt+1), ∑ z : Fin (dx+1),
    env.get w (coeffCoord a b r z) * gate (k := .complex) i.val a.val * gate (k := .complex) j.val b.val *
    gate (k := .complex) p.val r.val * gate (k := .complex) q.val z.val) = _
  simp only [pick]

attribute [local irreducible] coefficientSlot

def coefficientTests (v : ℂ) (ε : ℝ) : Tuple Tensor [C0,R0] :=
  .cons (fun _ => v) (.cons (fun _ => ε) .nil)

private theorem coefficientArgs_eval (w : Tensor (Coeffs nt nx dt dx)) (v : ℂ) (ε : ℝ)
    (i : Fin nt) (j : Fin nx) (p : Fin (dt+1)) (q : Fin (dx+1)) :
    (coefficientArgs i j p q).eval (.cons w (coefficientTests v ε)) =
      .cons (fun _ => w (coeffCoord i j p q)) (coefficientTests v ε) := by
  let env : Tuple Tensor [Coeffs nt nx dt dx,C0,R0] := .cons w (coefficientTests v ε)
  let value := (coefficientSlot (.here : Slot [Coeffs nt nx dt dx,C0,R0] _) i j p q).eval env
  change Tuple.cons value (coefficientTests v ε) = _
  rw [show value = fun _ => w (coeffCoord i j p q) from funext (coefficientSlot_eval _ env i j p q)]

private theorem equalityRow_eval (x v : ℂ) (ε : ℝ) (anchor : Bool) :
    let diff := x-(if anchor then v else 0)
    (equalityRow anchor).eval (.cons (fun _ => x) (coefficientTests v ε)) =
      .cons (fun _ => ε-(diff.re^2+diff.im^2)) .nil := by
  cases anchor <;> intro d
  all_goals
    change Tuple.cons (F := Tensor) (a := R0) (fun _ =>
      ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε-(d.re^2+d.im^2))) .nil = _
    simp [Coord]

theorem coefficient_eq_of_pass (w : Tensor (Coeffs nt nx dt dx)) (v : ℂ) (anchor : Bool)
    (i : Fin nt) (j : Fin nx) (p : Fin (dt+1)) (q : Fin (dx+1))
    (pass : ∀ ε > 0, (coefficientCheck i j p q anchor).Mem w (coefficientTests v ε)) :
    w (coeffCoord i j p q) = if anchor then v else 0 := by
  let expected := if anchor then v else 0
  let diff := w (coeffCoord i j p q) - expected
  have h (ε : ℝ) (he : 0 < ε) : 0 < -(diff.re^2+diff.im^2)+ε := by
    have h := pass ε he
    unfold Region.Mem coefficientCheck at h
    simp only [TensorMap.pipeMaps_eval, coefficientArgs_eval, equalityRow_eval] at h
    rw [add_comm,← sub_eq_add_neg]
    exact h.1 (fun k => Fin.elim0 k)
  have hz := (nonnegative_iff_positive_slack _).2 h
  have hr : diff.re = 0 := by nlinarith [sq_nonneg diff.re,sq_nonneg diff.im]
  have hi : diff.im = 0 := by nlinarith [sq_nonneg diff.re,sq_nonneg diff.im]
  exact sub_eq_zero.mp (Complex.ext hr hi)

private theorem pass_fold (rs : List (Region P T)) (w : Tensor P) (tests : Tuple Tensor T)
    (pass : (rs.foldr Region.inter ⟨[],.ret .nil⟩).Mem w tests) : ∀ r ∈ rs, r.Mem w tests := by
  induction rs with
  | nil => simp
  | cons r tail ih =>
    have h := (Region.inter_mem _ _ _ _).mp pass
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact h.1
    · exact ih h.2 a ha

private theorem constantCell_of_entries (t : Tensor (Vec (nt+1))) (x : Tensor (Vec (nx+1)))
    (c : Tensor (Coeffs nt nx dt dx)) (i : Fin nt) (j : Fin nx) (v : ℂ)
    (h : ∀ p q, c (coeffCoord i j p q) = if p.val = 0 ∧ q.val = 0 then v else 0) :
    (decodeHalf t x c).piece i.val j.val = C v := by
  simp only [decodeHalf, i.isLt,j.isLt,dite_true,h]
  rw [Finset.sum_eq_single (0 : Fin (dt+1))]
  · rw [Finset.sum_eq_single (0 : Fin (dx+1))]
    · simp
    · intro q _ hq
      have nq : q.val ≠ 0 := fun e => hq (Fin.ext e)
      simp [nq]
    · simp
  · intro p _ hp
    have np : p.val ≠ 0 := fun e => hp (Fin.ext e)
    simp [np]
  · simp

/-- Universal coefficient tests identify every checked cell with its common constant. -/
theorem constantHalf_of_checks (t : Tensor (Vec (nt+1))) (x : Tensor (Vec (nx+1)))
    (c : Tensor (Coeffs nt nx dt dx)) (cut : Fin (nt+1)) (v : ℂ)
    (pass : ∀ ε > 0, (constantHalfCheck cut).Mem c (coefficientTests v ε)) :
    ∀ (i : Fin nt), i.val < cut.val → ∀ (j : Fin nx), (decodeHalf t x c).piece i.val j.val = C v := by
  intro i hi j
  apply constantCell_of_entries
  intro p q
  let r := coefficientCheck i j p q (p.val == 0 && q.val == 0)
  have mem : r ∈ (initialCells cut).flatMap constantCellChecks := by
    unfold constantCellChecks initialCells
    exact List.mem_flatMap.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true hi⟩,
      List.mem_flatMap.mpr ⟨j,List.mem_finRange j,List.mem_flatMap.mpr
        ⟨p,List.mem_finRange p,List.mem_map.mpr ⟨q,List.mem_finRange q,rfl⟩⟩⟩⟩
  have h := coefficient_eq_of_pass c v (p.val == 0 && q.val == 0) i j p q
    (fun ε he => pass_fold _ _ _ (pass ε he) r mem)
  simpa only [Bool.and_eq_true,beq_iff_eq] using h

private theorem flatCell_of_entries (t : Tensor (Vec (nt+1))) (x : Tensor (Vec (nx+1)))
    (c : Tensor (Coeffs nt nx dt dx)) (i : Fin nt) (j : Fin nx) (v : ℂ)
    (h : ∀ q, c (coeffCoord i j 0 q) = if q.val = 0 then v else 0) :
    atFirst 0 ((decodeHalf t x c).piece i.val j.val) = C v := by
  simp only [decodeHalf, i.isLt,j.isLt,dite_true,atFirst,map_sum,map_mul,map_pow,bind₁_C_right,bind₁_X_right]
  change (∑ p : Fin (dt+1), ∑ q : Fin (dx+1), C (c (coeffCoord i j p q)) *
    (C (0:ℂ))^p.val * X 1^q.val) = _
  rw [Finset.sum_eq_single (0 : Fin (dt+1))]
  · simp only [h,Fin.val_zero,pow_zero,mul_one]
    rw [Finset.sum_eq_single (0 : Fin (dx+1))]
    · simp
    · intro q _ hq
      have nq : q.val ≠ 0 := fun e => hq (Fin.ext e)
      simp [nq]
    · simp
  · intro p _ hp
    have np : p.val ≠ 0 := fun e => hp (Fin.ext e)
    simp [np]
  · simp

theorem flatHalf_of_checks (t : Tensor (Vec (nt+1))) (x : Tensor (Vec (nx+1)))
    (c : Tensor (Coeffs nt nx dt dx)) (i : Fin nt) (v : ℂ)
    (pass : ∀ ε > 0, (flatHalfCheck i).Mem c (coefficientTests v ε)) :
    ∀ j : Fin nx, atFirst 0 ((decodeHalf t x c).piece i.val j.val) = C v := by
  intro j
  apply flatCell_of_entries
  intro q
  let r := coefficientCheck i j (0 : Fin (dt+1)) q (q.val == 0)
  have mem : r ∈ (List.finRange nx).flatMap (fun j => (List.finRange (dx+1)).map fun q =>
      coefficientCheck i j 0 q (q.val == 0)) :=
    List.mem_flatMap.mpr ⟨j,List.mem_finRange j,List.mem_map.mpr ⟨q,List.mem_finRange q,rfl⟩⟩
  have h := coefficient_eq_of_pass c v (q.val == 0) i j 0 q
    (fun ε he => pass_fold _ _ _ (pass ε he) r mem)
  simpa only [beq_iff_eq] using h

private theorem anchorSlot_eval (w : Slot Γ (CVec width)) (env : Tuple Tensor Γ)
    (i : Fin width) (o : Coord []) :
    (anchorSlot w i).eval env o = env.get w (vecCoord i) := by
  change (∑ j : Coord [width], env.get w j * gate (k := .complex) i.val (j 0).val) = _
  rw [sumVector]
  exact pick i (env.get w ∘ vecCoord)

private theorem scalarAnchorArgs_eval (s : ScalarBlock width) (w : Tensor (CVec width))
    (a : Fin width) (ε : ℝ) :
    let b := scalarTables s w
    (scalarAnchorArgs s a).eval (.cons w (slack ε)) =
      .cons (b.get .here) (.cons (b.get (.next .here)) (.cons (b.get (.next (.next .here)))
        (.cons (b.get (.next (.next (.next .here)))) (.cons (b.get (.next (.next (.next (.next .here)))))
          (.cons (fun _ => ε) (.cons (fun _ => w (vecCoord a)) .nil)))))) := by
  intro b
  let env : Tuple Tensor [CVec width,R0] := .cons w (slack ε)
  let raw := (anchorSlot (.here : Slot [CVec width,R0] _) a).eval env
  have h : raw = fun _ => w (vecCoord a) := funext (anchorSlot_eval _ env a)
  unfold scalarAnchorArgs
  rw [TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  let unpack := JoinedScalar.unpack s.radial s.upper s.lower s.radialDegree s.upperDegree s.lowerDegree
  change ((unpack.eval ((scalarArgs s).eval (.cons w (.cons (fun _ => ε) .nil)))).append
    (.cons raw .nil)) = _
  rw [scalarArgs_eval,scalarTables_slack,h]
  rfl

private theorem scalarFormUpper_mem (s : ScalarBlock width) (w : Tensor (CVec width)) (a : Fin width)
    (r : Region (Coeffs s.radial s.upper s.radialDegree s.upperDegree) [C0,R0]) (ε : ℝ) :
    (scalarFormUpper s a r).Mem w (slack ε) ↔
      r.Mem ((scalarTables s w).get (.next (.next (.next .here)))) (coefficientTests (w (vecCoord a)) ε) := by
  unfold Region.Mem scalarFormUpper
  simp only [TensorMap.pipeMaps_eval, scalarAnchorArgs_eval]
  rfl

private theorem scalarFormLower_mem (s : ScalarBlock width) (w : Tensor (CVec width)) (a : Fin width)
    (r : Region (Coeffs s.radial s.lower s.radialDegree s.lowerDegree) [C0,R0]) (ε : ℝ) :
    (scalarFormLower s a r).Mem w (slack ε) ↔
      r.Mem ((scalarTables s w).get (.next (.next (.next (.next .here))))) (coefficientTests (w (vecCoord a)) ε) := by
  unfold Region.Mem scalarFormLower
  simp only [TensorMap.pipeMaps_eval, scalarAnchorArgs_eval]
  rfl

private theorem readCoreArgs_eval (s : ScalarBlock width) (w : Tensor (CVec width))
    (a : Fin width) (ε : ℝ) :
    let b := scalarTables s w
    (readCoreArgs s a).eval (.cons w (slack ε)) =
      .cons (b.get .here) (.cons (b.get (.next .here)) (.cons (b.get (.next (.next .here)))
        (.cons (b.get (.next (.next (.next .here)))) (.cons (b.get (.next (.next (.next (.next .here)))))
          (.cons (fun _ => ε) (.cons (fun _ => readReal w a) .nil)))))) := by
  intro b
  let env : Tuple Tensor [CVec width,R0] := .cons w (slack ε)
  let raw := (CellRows.endpoint (.here : Slot [CVec width,R0] _) a).eval env
  have h : raw = fun _ => readReal w a := funext (CellRows.endpoint_eval _ env a)
  unfold readCoreArgs
  rw [TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  let unpack := JoinedScalar.unpack s.radial s.upper s.lower s.radialDegree s.upperDegree s.lowerDegree
  change ((unpack.eval ((scalarArgs s).eval (.cons w (.cons (fun _ => ε) .nil)))).append
    (.cons raw .nil)) = _
  rw [scalarArgs_eval,scalarTables_slack,h]
  rfl

private theorem coreRadius_eq (s : ScalarBlock width) (w : Tensor (CVec width))
    (cut : Fin (s.radial+1)) (a : Fin width)
    (pass : ∀ ε > 0, (coreRadiusCheck s cut a).Mem w (slack ε)) :
    readReal w a = (scalarTables s w).get .here (vecCoord cut) := by
  let t := (scalarTables s w).get .here
  have knot : (∑ j : Coord [s.radial+1], gate (k := .real) (j 0).val cut.val * t j) =
      t (vecCoord cut) := by
    rw [sumVector]
    change (∑ j : Fin (s.radial+1), gate (k := .real) j.val cut.val * t (vecCoord j)) = _
    simp [gate_real_fin,ite_mul]
  let d := t (vecCoord cut)-readReal w a
  by_contra ne
  have hd : d ≠ 0 := fun eq => ne (sub_eq_zero.mp eq).symm
  have h := pass |d| (abs_pos.mpr hd)
  unfold Region.Mem coreRadiusCheck at h
  simp only [TensorMap.pipeMaps_eval,readCoreArgs_eval] at h
  have pos := h.1 (fun i => Fin.elim0 i)
  change 0 < ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    (|d|-Real.sqrt (((∑ j : Coord [s.radial+1], gate (k := .real) (j 0).val cut.val * t j)-readReal w a)^2)) at pos
  simp [knot,← show d = t (vecCoord cut)-readReal w a from rfl, Real.sqrt_sq_eq_abs,Coord] at pos

theorem scalar_core_of_pass (s : ScalarBlock width) (w : Tensor (CVec width))
    (core : CoreLayout s) (central : Fin width) (d a : ℕ)
    (pos : 0 < readReal w central) (joined : IsJoinedScalar a (decodeScalar s d w))
    (pass : ∀ ε > 0, (scalarCoreCheck s core central).Mem w (slack ε)) :
    IsConstantCore (readReal w central) (decodeScalar s d w) := by
  rw [scalar_decode_eq] at joined ⊢
  let b := scalarTables s w
  let t := b.get .here
  let xu := b.get (.next .here)
  let xl := b.get (.next (.next .here))
  let up := b.get (.next (.next (.next .here)))
  let low := b.get (.next (.next (.next (.next .here))))
  let anchor := w (vecCoord core.anchor)
  have checked (ε : ℝ) (he : 0 < ε) := pass ε he
  simp only [scalarCoreCheck, Region.inter_mem] at checked
  have eq := coreRadius_eq s w core.cut central (fun ε he => (checked ε he).1)
  have upOK := constantHalf_of_checks t xu up core.cut anchor
    (fun ε he => (scalarFormUpper_mem s w _ _ ε).1 (checked ε he).2.1)
  have loOK := constantHalf_of_checks t xl low core.cut anchor
    (fun ε he => (scalarFormLower_mem s w _ _ ε).1 (checked ε he).2.2)
  have mono : StrictMono (t ∘ vecCoord) := List.pairwise_ofFn.mp joined.upper.mesh.t_sorted
  refine ⟨pos, ?_, anchor, ?_⟩
  · rw [eq]
    exact List.mem_ofFn.mpr ⟨core.cut,rfl⟩
  · intro i hi hk
    have ii : i < s.radial := by
      change i < cellCount (List.ofFn (t ∘ vecCoord)) at hi
      rwa [cellCount_ofFn (n := s.radial) t] at hi
    let I : Fin s.radial := ⟨i,ii⟩
    have kI : t (vecCoord I.succ) ≤ t (vecCoord core.cut) := by
      change (List.ofFn (t ∘ vecCoord)).getD I.succ.val 1 ≤ readReal w central at hk
      rwa [knot_getD (n := s.radial) t I.succ,eq] at hk
    have hI : I.val < core.cut.val := by
      have res := (mono.le_iff_le).mp kI
      change I.val+1 ≤ core.cut.val at res
      omega
    constructor
    · intro j hj
      change j < cellCount (List.ofFn (xu ∘ vecCoord)) at hj
      rw [cellCount_ofFn (n := s.upper) xu] at hj
      exact upOK I hI ⟨j,hj⟩
    · intro j hj
      change j < cellCount (List.ofFn (xl ∘ vecCoord)) at hj
      rw [cellCount_ofFn (n := s.lower) xl] at hj
      exact loOK I hI ⟨j,hj⟩

theorem scalar_flat_of_pass (s : ScalarBlock width) (w : Tensor (CVec width))
    (origin : FlatLayout s) (d : ℕ)
    (pass : ∀ ε > 0, (scalarFlatCheck s origin).Mem w (slack ε)) :
    IsFlatAtOrigin (decodeScalar s d w) := by
  rw [scalar_decode_eq]
  let b := scalarTables s w
  let t := b.get .here
  let xu := b.get (.next .here)
  let xl := b.get (.next (.next .here))
  let up := b.get (.next (.next (.next .here)))
  let low := b.get (.next (.next (.next (.next .here))))
  let anchor := w (vecCoord origin.anchor)
  let i : Fin s.radial := ⟨0,origin.radial_pos⟩
  have checked (ε : ℝ) (he : 0 < ε) := pass ε he
  simp only [scalarFlatCheck, Region.inter_mem] at checked
  have upOK := flatHalf_of_checks t xu up i anchor
    (fun ε he => (scalarFormUpper_mem s w _ _ ε).1 (checked ε he).1)
  have loOK := flatHalf_of_checks t xl low i anchor
    (fun ε he => (scalarFormLower_mem s w _ _ ε).1 (checked ε he).2)
  refine ⟨anchor,?_,?_⟩
  · intro j hj
    change j < cellCount (List.ofFn (xu ∘ vecCoord)) at hj
    rw [cellCount_ofFn (n := s.upper) xu] at hj
    exact upOK ⟨j,hj⟩
  · intro j hj
    change j < cellCount (List.ofFn (xl ∘ vecCoord)) at hj
    rw [cellCount_ofFn (n := s.lower) xl] at hj
    exact loOK ⟨j,hj⟩

private theorem liftSlack_mem (r : Region (CVec width) Tests) (w : Tensor (CVec width))
    (ε u v : Tensor R0) :
    (liftSlack r).Mem w (.cons ε (.cons u (.cons v .nil))) ↔ r.Mem w (.cons ε .nil) := by
  unfold Region.Mem liftSlack
  simp only [TensorMap.pipeMaps_eval]
  rfl

def weightWitness (s : Layout width c e m) (forms : ShapeLayout s)
    (w : (fullWeightCertificate s forms).witness) : (certificate s).witness := by
  refine ⟨w.val,?_⟩
  intro xs hp
  cases xs with | cons ε xs =>
  cases xs
  let z : Tensor R0 := fun _ => 0
  have pre := (liftSlack_mem (certificate s).premise w.val ε z z).2 hp
  have h := w.property (.cons ε (.cons z (.cons z .nil))) pre
  simp only [fullWeightCertificate, Region.inter_mem] at h
  exact (liftSlack_mem _ _ ε z z).1 h.1

private theorem checkedShape (s : Layout width c e m) (forms : ShapeLayout s)
    (w : (fullWeightCertificate s forms).witness)
    (r : Region (CVec width) SignTests) (hr : r ∈ weightShapeChecks s forms) :
    ∀ ε > 0, ∀ u v, r.Mem w.val (signTests ε u v) := by
  intro ε he u v
  have hp : (certificate s).premise.Mem w.val (slack ε) := by
    unfold Region.Mem
    exact ⟨fun _ => he,trivial⟩
  have lift := (liftSlack_mem _ _ _ (fun _ => u) (fun _ => v)).2 hp
  have h := w.property (signTests ε u v) lift
  simp only [fullWeightCertificate, Region.inter_mem] at h
  exact pass_fold _ _ _ h.2 r hr

private theorem checkedShapeSlack (s : Layout width c e m) (forms : ShapeLayout s)
    (w : (fullWeightCertificate s forms).witness)
    (r : Region (CVec width) Tests) (hr : liftSlack r ∈ weightShapeChecks s forms) :
    ∀ ε > 0, r.Mem w.val (slack ε) := by
  intro ε he
  exact (liftSlack_mem _ _ _ _ _).1 (checkedShape s forms w _ hr ε he 0 0)

/-- The packed witness proves the complete paper weight predicate, including
the shared core cutoff, flat origin traces and real nonnegativity. -/
theorem isWeightValues (s : Layout width c e m) (forms : ShapeLayout s)
    (w : (fullWeightCertificate s forms).witness) : IsWeightValues (decodeWeights s w.val) := by
  let v := weightWitness s forms w
  have pos := (chart_bounds s v).2.1
  have classMem (i : Fin c) (r : Region (CVec width) SignTests)
      (h : r ∈ [liftSlack (scalarCoreCheck (s.strain i) (forms.strain i) s.centralRadius),
        liftSlack (scalarCoreCheck (s.vorticity i) (forms.vorticity i) s.centralRadius),
        scalarSignCheck (s.strain i)]) : r ∈ weightShapeChecks s forms := by
    unfold weightShapeChecks
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,h⟩))
  have epsMem (i : Fin e) (r : Region (CVec width) SignTests)
      (h : r ∈ [liftSlack (scalarFlatCheck (s.eps i).weight (forms.eps i)),
        scalarSignCheck (s.eps i).weight]) : r ∈ weightShapeChecks s forms := by
    unfold weightShapeChecks
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,h⟩))
  have muMem (i : Fin m) (r : Region (CVec width) SignTests)
      (h : r ∈ [liftSlack (scalarFlatCheck (s.mu i).weight (forms.mu i)),
        scalarSignCheck (s.mu i).weight]) : r ∈ weightShapeChecks s forms := by
    unfold weightShapeChecks
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,h⟩)
  have strainJoin (i : Fin c) := scalar_joined (s.strain i) v.val 0 2
    (checked s v _ (classCheck_mem s i _ (by simp)))
  have vortJoin (i : Fin c) := scalar_joined (s.vorticity i) v.val 0 2
    (checked s v _ (classCheck_mem s i _ (by simp)))
  have epsJoin (i : Fin e) := scalar_joined (s.eps i).weight v.val 1 0
    (checked s v _ (epsCheck_mem s i _ (by simp)))
  have muJoin (i : Fin m) := scalar_joined (s.mu i).weight v.val 2 0
    (checked s v _ (muCheck_mem s i _ (by simp)))
  exact isWeightValues_of_shapeChecks s v
    (fun i => scalar_core_of_pass (s.strain i) w.val (forms.strain i) s.centralRadius 0 2 pos (strainJoin i)
      (checkedShapeSlack s forms w _ (classMem i _ (by simp))))
    (fun i => scalar_core_of_pass (s.vorticity i) w.val (forms.vorticity i) s.centralRadius 0 2 pos (vortJoin i)
      (checkedShapeSlack s forms w _ (classMem i _ (by simp))))
    (fun i => scalar_flat_of_pass (s.eps i).weight w.val (forms.eps i) 1
      (checkedShapeSlack s forms w _ (epsMem i _ (by simp))))
    (fun i => scalar_flat_of_pass (s.mu i).weight w.val (forms.mu i) 2
      (checkedShapeSlack s forms w _ (muMem i _ (by simp))))
    (fun i => scalar_nonnegative_of_checks _ _ _ _ (strainJoin i)
      (checkedShape s forms w _ (classMem i _ (by simp))))
    (fun i => scalar_nonnegative_of_checks _ _ _ _ (epsJoin i)
      (checkedShape s forms w _ (epsMem i _ (by simp))))
    (fun i => scalar_nonnegative_of_checks _ _ _ _ (muJoin i)
      (checkedShape s forms w _ (muMem i _ (by simp))))

end
end AlpogeBuckmaster.Translation.WeightEnclosure
