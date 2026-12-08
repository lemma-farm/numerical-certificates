import Certificate.InstanceDataWeightMirror
import Translation.WeightEnclosure
import Translation.AppendBlock

namespace AlpogeBuckmaster.Translation.InstanceDataWeightMirror

open NumericalCertificates RealNode ComplexNode Splines
open Breakdown.CertCell.Instance
open WeightEnclosure
open TensorMap (pipeMaps_eval pairMaps_eval)
open private lookup sumPositions from NumericalCertificates.Real
open private select_lift select_all from Translation.AppendBlock
noncomputable section

private def distance : (k : Kind) → Scalar k → Scalar k → ℝ
  | .int, x, y => ((x-y : ℤ) : ℝ)^2
  | .real, x, y => (x-y)^2
  | .complex, x, y => (x.re-y.re)^2 + (x.im-y.im)^2

private theorem squareDifference_eval (x y : Expr V k) (env : ∀ {a}, V a → Scalar a) :
    (squareDifference x y).eval env = distance k (x.eval env) (y.eval env) := by
  cases k <;> rfl

private theorem distance_nonneg (k : Kind) (x y : Scalar k) : 0 ≤ distance k x y := by
  cases k
  · exact sq_nonneg _
  · exact sq_nonneg _
  · exact add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem distance_zero (k : Kind) (x y : Scalar k) (h : distance k x y = 0) : x = y := by
  cases k with
  | int =>
    change (((x-y : ℤ) : ℝ)^2) = 0 at h
    exact sub_eq_zero.mp (Int.cast_eq_zero.mp (sq_eq_zero_iff.mp h))
  | real =>
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)
  | complex =>
    change (x.re-y.re)^2 + (x.im-y.im)^2 = 0 at h
    have re : (x.re-y.re)^2 = 0 := le_antisymm (by linarith [sq_nonneg (x.im-y.im)]) (sq_nonneg _)
    have im : (x.im-y.im)^2 = 0 := le_antisymm (by linarith [sq_nonneg (x.re-y.re)]) (sq_nonneg _)
    exact Complex.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp re)) (sub_eq_zero.mp (sq_eq_zero_iff.mp im))

private theorem sameIndex_eval (t : TensorTy) (u v : Coord t.shape)
    (a b : Tensor t) (o : Coord []) (is : List (Fin t.shape.length)) :
    (sameIndex t is).eval (lookup o (.cons u (.cons v .nil)) (.cons a (.cons b .nil))) =
      if ∀ i ∈ is, u i = v i then 1 else 0 := by
  induction is with
  | nil => norm_num [sameIndex, Expr.eval]
  | cons i is ih =>
    change (((if ((u i).val : ℤ) - (v i).val = 0 then 1 else 0 : ℤ) : ℝ) *
      (sameIndex t is).eval (lookup o (.cons u (.cons v .nil)) (.cons a (.cons b .nil)))) = _
    rw [ih]
    have gate : ((u i).val : ℤ) - (v i).val = 0 ↔ u i = v i := by simp [sub_eq_zero, Fin.val_inj]
    by_cases h : u i = v i <;> simp [gate,h]

private theorem tensorMargin_eval (t : TensorTy) (a b : Tensor t) (ε : ℝ) (o : Coord []) :
    ((tensorMargin t).eval (.cons a (.cons b (.cons (fun _ => ε) .nil)))).get .here o =
      ε - ∑ i : Coord t.shape, distance t.kind (a i) (b i) := by
  let x : Expr (Variable [] [t,t]) t.kind := .var (.entry .here)
  let y : Expr (Variable [] [t,t]) t.kind := .var (.entry (.next .here))
  let error (o : Coord []) := ∑ u : Coord t.shape, ∑ v : Coord t.shape,
      (squareDifference x y * sameIndex t (List.finRange t.shape.length)).eval
        (lookup o (.cons u (.cons v .nil)) (.cons a (.cons b .nil)))
  have exact_error (o : Coord []) : error o = ∑ i : Coord t.shape, distance t.kind (a i) (b i) := by
    have eqMask (u v : Coord t.shape) :
        (∀ i ∈ List.finRange t.shape.length, u i = v i) ↔ u = v := by
      simp [List.mem_finRange, funext_iff]
    simp only [error, Expr.eval, squareDifference_eval, sameIndex_eval, eqMask]
    simp [x, y, Expr.eval, lookup, Tuple.get, mul_ite]
  change (∑ i : Coord [], ∑ _ : Coord [], (ε - error i)) = _
  simp [exact_error, Coord]

private theorem single {t : TensorTy} (r : Tuple Tensor [t]) : r = .cons (r.get .here) .nil := by
  cases r with | cons x tail => cases tail; rfl

/-- For positive slack approaching zero, the same two coefficient views are equal. -/
theorem equality_of_check {P t : TensorTy} (a b : TensorMap [P] [t]) (w : Tensor P)
    (pass : ∀ ε : ℝ, 0 < ε → (equalityCheck a b).Mem w (slack ε)) :
    (a.eval (.cons w .nil)).get .here = (b.eval (.cons w .nil)).get .here := by
  let L := a.eval (.cons w .nil)
  let R := b.eval (.cons w .nil)
  let err := ∑ i : Coord t.shape, distance t.kind (L.get .here i) (R.get .here i)
  have bounds (ε : ℝ) (hε : 0 < ε) : 0 < -err + ε := by
    have hp := pass ε hε
    unfold Region.Mem at hp
    dsimp only [equalityCheck] at hp
    rw [pipeMaps_eval, pairMaps_eval, pipeMaps_eval, pairMaps_eval] at hp
    change allPositive [[]] ((tensorMargin t).eval ((L.append R).append (.cons (fun _ => ε) .nil))) at hp
    rw [single L, single R] at hp
    let o : Coord [] := fun j => Fin.elim0 j
    have m := hp.1 o
    change 0 < ((tensorMargin t).eval (.cons (L.get .here) (.cons (R.get .here)
      (.cons (fun _ => ε) .nil)))).get .here o at m
    rw [tensorMargin_eval] at m
    change 0 < ε-err at m
    linarith
  have h := (nonnegative_iff_positive_slack _).2 bounds
  funext i
  apply distance_zero
  apply le_antisymm _ (distance_nonneg _ _ _)
  have hi : distance t.kind (L.get .here i) (R.get .here i) ≤ err :=
    Finset.single_le_sum (fun j _ => distance_nonneg t.kind (L.get .here j) (R.get .here j))
      (Finset.mem_univ i)
  linarith

private theorem tail_eval {t : TensorTy} (x : Tensor t) (xs : Tuple Tensor ts) :
    (tail t ts).eval (.cons x xs) = xs := by
  unfold tail TensorMap.eval
  rw [select_lift, select_all]

attribute [local irreducible] Region.Mem

private theorem tables_eq {P : TensorTy} (ts : List TensorTy) (a b : TensorMap [P] ts) (w : Tensor P)
    (pass : ∀ ε : ℝ, 0 < ε → (compareTables ts a b).Mem w (slack ε)) :
    a.eval (.cons w .nil) = b.eval (.cons w .nil) := by
  induction ts with
  | nil =>
    cases a.eval (.cons w .nil)
    cases b.eval (.cons w .nil)
    rfl
  | cons t ts ih =>
    have checks (ε : ℝ) (hε : 0 < ε) := pass ε hε
    simp only [compareTables, Region.inter_mem] at checks
    have h := equality_of_check (a.pipeMaps (head t ts)) (b.pipeMaps (head t ts)) w
      (fun ε hε => (checks ε hε).1)
    have q := ih (a.pipeMaps (tail t ts)) (b.pipeMaps (tail t ts)) (fun ε hε => (checks ε hε).2)
    rw [pipeMaps_eval, pipeMaps_eval] at h q
    cases ha : a.eval (.cons w .nil) with | cons x xs =>
      cases hb : b.eval (.cons w .nil) with | cons y ys =>
        rw [ha,hb] at h q
        change x = y at h
        rw [tail_eval, tail_eval] at q
        exact congrArg₂ Tuple.cons h q

private theorem zeroArgs_eval (w : Tensor P) :
    (zeroArgs P).eval (.cons w .nil) = .cons w (.cons (fun _ => 0) .nil) := by
  change Tuple.cons (F := Tensor) w (.cons (a := R0) (fun _ => ((0 : ℤ) : ℝ)) .nil) = _
  norm_num

private def unpacked (s : ScalarBlock width) (w : Tensor (CVec width)) :=
  (JoinedScalar.unpack s.radial s.upper s.lower s.radialDegree s.upperDegree s.lowerDegree).eval
    (.cons (scalarData s w) (.cons (fun _ => 0) .nil))

private theorem scalarTables_eval (s : ScalarBlock width) (w : Tensor (CVec width)) :
    let t := unpacked s w
    (scalarTables s).eval (.cons w .nil) =
      .cons (t.get .here) (.cons (t.get (.next .here)) (.cons (t.get (.next (.next .here)))
        (.cons (t.get (.next (.next (.next .here))))
          (.cons (t.get (.next (.next (.next (.next .here))))) .nil)))) := by
  intro t
  unfold scalarTables
  rw [pipeMaps_eval,pipeMaps_eval,pipeMaps_eval,zeroArgs_eval,scalarArgs_eval]
  rfl

private theorem flippedScalarTables_eval (s : ScalarBlock width) (w : Tensor (CVec width)) :
    let t := unpacked s w
    (flippedScalarTables s).eval (.cons w .nil) =
      .cons (t.get .here) (.cons (t.get (.next (.next .here))) (.cons (t.get (.next .here))
        (.cons (t.get (.next (.next (.next (.next .here)))))
          (.cons (t.get (.next (.next (.next .here)))) .nil)))) := by
  intro t
  unfold flippedScalarTables
  rw [pipeMaps_eval,pipeMaps_eval,pipeMaps_eval,zeroArgs_eval,scalarArgs_eval]
  rfl

private theorem stepTables_eval (s : StepBlock width) (w : Tensor (CVec width)) :
    (stepTables s).eval (.cons w .nil) = stepData s w := by
  unfold stepTables
  rw [pipeMaps_eval,pipeMaps_eval,zeroArgs_eval,stepArgs_eval]
  rfl

attribute [local irreducible] stepData in
private theorem flippedStepTables_eval (s : StepBlock width) (w : Tensor (CVec width)) :
    let t := stepData s w
    (flippedStepTables s).eval (.cons w .nil) =
      .cons (t.get .here) (.cons (t.get (.next .here)) (.cons (t.get (.next (.next (.next .here))))
        (.cons (t.get (.next (.next .here))) .nil))) := by
  intro t
  unfold flippedStepTables
  rw [pipeMaps_eval,pipeMaps_eval,zeroArgs_eval,stepArgs_eval]
  rfl

private theorem reject_false (w : Tensor P) (h : (reject P).Mem w (slack 1)) : False := by
  unfold Region.Mem at h
  have pos := h.1 (fun i => Fin.elim0 i)
  change 0 < ((0 : ℤ) : ℝ) at pos
  norm_num at pos

private theorem decodeScalar_tables (s : ScalarBlock width) (w : Tensor (CVec width)) (d : ℕ) :
    let t := unpacked s w
    decodeScalar s d w = PlaneJoins.decode d (t.get .here) (t.get (.next .here))
      (t.get (.next (.next .here))) (t.get (.next (.next (.next .here))))
      (t.get (.next (.next (.next (.next .here))))) := rfl

attribute [local irreducible] stepData unpacked scalarTables flippedScalarTables
  stepTables flippedStepTables compareTables

/-- Every half of the decoded scalar is the corresponding reflected half of
the same packed spline, with one shared radial chart and decay. -/
theorem scalar_mirror (src dst : ScalarBlock width) (w : Tensor (CVec width)) (decay : ℕ)
    (pass : ∀ ε : ℝ, 0 < ε → (scalarCheck src dst).Mem w (slack ε)) :
    decodeScalar dst decay w = (decodeScalar src decay w).mirror := by
  have shape : ScalarShape src dst := by
    by_contra h
    exact reject_false w (by simpa only [scalarCheck,dite_eq_right h] using pass 1 zero_lt_one)
  have checked (ε : ℝ) (hε : 0 < ε) : (alignedScalarCheck src dst shape).Mem w (slack ε) := by
    simpa only [scalarCheck,dite_eq_left shape] using pass ε hε
  clear pass
  rcases src with ⟨nt,nu,nl,dt,du,dl,off,hs⟩
  rcases dst with ⟨nt',nu',nl',dt',du',dl',off',hd⟩
  have align : nt = nt' ∧ nu = nl' ∧ nl = nu' ∧ dt = dt' ∧ du = dl' ∧ dl = du' := shape
  obtain ⟨hrt,hru,hrl,hdt,hdu,hdl⟩ := align
  subst nt'
  subst nl'
  subst nu'
  subst dt'
  subst dl'
  subst du'
  let a : ScalarBlock width := ⟨nt,nu,nl,dt,du,dl,off,hs⟩
  let b : ScalarBlock width := ⟨nt,nl,nu,dt,dl,du,off',hd⟩
  have equal := tables_eq _ (scalarTables a) (flippedScalarTables b) w checked
  rw [scalarTables_eval, flippedScalarTables_eval] at equal
  let decode (t : Tuple Tensor (ScalarTables nt nu nl dt du dl)) :=
    PlaneJoins.decode decay (t.get .here) (t.get (.next .here)) (t.get (.next (.next .here)))
      (t.get (.next (.next (.next .here)))) (t.get (.next (.next (.next (.next .here)))))
  rw [decodeScalar_tables, decodeScalar_tables]
  exact congrArg ChartScalar.mirror (congrArg decode equal.symm)

open private matrixEntry from Translation.WeightEnclosure

private def stepOfTables (decay : ℤ)
    (t : Tuple Tensor [Vec (nt+1),Vec (nx+1),Mat nt nx,Mat nt nx]) : StepDatum :=
  ⟨⟨List.ofFn (t.get .here ∘ vecCoord),List.ofFn (t.get (.next .here) ∘ vecCoord)⟩,
    matrixEntry (t.get (.next (.next .here))), matrixEntry (t.get (.next (.next (.next .here)))), decay⟩

private theorem decodeStep_tables (s : StepBlock width) (w : Tensor (CVec width)) :
    decodeStep s w = stepOfTables s.decay (stepData s w) := rfl

private theorem decodedSteps_mirror (decay : ℤ)
    (a b : Tuple Tensor [Vec (nt+1),Vec (nx+1),Mat nt nx,Mat nt nx])
    (h : a = .cons (b.get .here) (.cons (b.get (.next .here))
      (.cons (b.get (.next (.next (.next .here)))) (.cons (b.get (.next (.next .here))) .nil)))) :
    stepOfTables decay b = (stepOfTables decay a).mirror :=
  congrArg StepDatum.mirror (congrArg (stepOfTables decay) h.symm)

/-- Both value tables are swapped on the same decoded step mesh. The check
also identifies the stored step decays. -/
theorem step_mirror (src dst : StepBlock width) (w : Tensor (CVec width))
    (pass : ∀ ε : ℝ, 0 < ε → (stepCheck src dst).Mem w (slack ε)) :
    decodeStep dst w = (decodeStep src w).mirror := by
  have shape : StepShape src dst := by
    by_contra h
    exact reject_false w (by simpa only [stepCheck,dite_eq_right h] using pass 1 zero_lt_one)
  have checked (ε : ℝ) (hε : 0 < ε) : (alignedStepCheck src dst shape).Mem w (slack ε) := by
    simpa only [stepCheck,dite_eq_left shape] using pass ε hε
  clear pass
  rcases src with ⟨nt,nx,d,off,hs⟩
  rcases dst with ⟨nt',nx',d',off',hd⟩
  have align : nt = nt' ∧ nx = nx' ∧ d = d' := shape
  obtain ⟨hrt,hrx,hdx⟩ := align
  subst nt'
  subst nx'
  subst d'
  let a : StepBlock width := ⟨nt,nx,d,off,hs⟩
  let b : StepBlock width := ⟨nt,nx,d,off',hd⟩
  have equal := tables_eq _ (stepTables a) (flippedStepTables b) w checked
  rw [stepTables_eval, flippedStepTables_eval] at equal
  rw [decodeStep_tables, decodeStep_tables]
  exact decodedSteps_mirror d _ _ equal

end
end AlpogeBuckmaster.Translation.InstanceDataWeightMirror
