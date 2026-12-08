import Translation.ProfileTime
import Translation.RowShiftPhase

namespace AlpogeBuckmaster.Translation.ProfileTime
open NumericalCertificates RealNode ProfileField Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation
open private FieldSpec.payload from Certificate.ProfileField
open private eval_add eval_mul_add from Auxiliary.AffineEvaluation
noncomputable section

private theorem fieldAt_eval (c : Chart) (g : FieldSpec) (offset : ℕ) (w : Tensor (Vec n))
    (q : Tensor (Vec c.parameters)) (σ : Tensor R0) (y : Tensor (Vec 3)) :
    (fieldAt c g n offset).eval (.cons w (.cons q (.cons σ (.cons y .nil)))) =
      (ProfileTime.evaluate (g.chart c) g.members).eval (.cons
        ((extract c g offset (.here : Slot [Vec n] _)).eval (.cons w .nil))
        (.cons q (.cons σ (.cons y .nil)))) := by
  let project : TensorMap (Query c n)
      [ProfileField.Data (g.chart c) g.members,Vec (g.chart c).parameters,R0,Vec 3] :=
    tensorMap [ww,qq,ss,yy] =>
      letTensor block : ProfileField.Data (g.chart c) g.members := extract c g offset ww;
      yieldTensors [block,qq,ss,yy]
  change (project.pipeMaps (ProfileTime.evaluate (g.chart c) g.members)).eval _ = _
  rw [TensorMap.pipeMaps_eval]
  rfl

set_option maxHeartbeats 1000000 in
private theorem tangents_eval (c : Chart) (gs : List FieldSpec) (start offset : ℕ) (w : Tensor (Vec n))
    (q : Tensor (Vec c.parameters)) (σ : Tensor R0) (y : Tensor (Vec 3)) (i : Fin 3) :
    let env := Tuple.cons w (.cons q (.cons σ (.cons y .nil)))
    ((tangents c n start offset gs).eval env).get .here (vecCoord i) =
      ∑ j : Fin gs.length, vectorEntry q (start+j.val) *
        ((fieldAt c (gs.get j) n (offset + ((gs.take j.val).map FieldSpec.payload).sum)).eval env).get .here
          (vecCoord i) := by
  induction gs generalizing start offset with
  | nil =>
    dsimp only
    rw [tangents]
    change (0 : ℝ) = _
    exact Finset.sum_empty.symm
  | cons g gs ih =>
    let env := Tuple.cons w (.cons q (.cons σ (.cons y .nil)))
    let a := (fieldAt c g n offset).eval env
    let b := (tangents c n (start+1) (offset+FieldSpec.payload g) gs).eval env
    let coord : TensorMap [Vec n,Vec c.parameters,R0,Vec 3] [R0] := tensorMap [_w,q,_σ,_y] =>
      letTensor u : R0 := ∑ᵀ over [q[j] as v] => δ[j, .integer start]*v;
      yieldTensors [u]
    have coeff : (coord.eval env).get .here (fun e => Fin.elim0 e) = vectorEntry q start :=
      sum_delta_vector q start
    have expand : ((tangents c n start offset (g::gs)).eval env).get .here (vecCoord i) =
        vectorEntry q start * a.get .here (vecCoord i) + b.get .here (vecCoord i) := by
      rw [tangents, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pairMaps_eval]
      exact (eval_mul_add (coord.eval env) a b i).trans (by rw [coeff])
    change ((tangents c n start offset (g::gs)).eval env).get .here (vecCoord i) = _
    rw [expand,
      show b.get .here (vecCoord i) = _ from ih (start+1) (offset+FieldSpec.payload g)]
    change _ = ∑ j : Fin (gs.length+1), vectorEntry q (start+j.val) *
      ((fieldAt c ((g::gs).get j) n (offset + (((g::gs).take j.val).map FieldSpec.payload).sum)).eval env).get
        .here (vecCoord i)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.get_cons_zero,
      Fin.val_succ, List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc, List.get_cons_succ']
    rw [add_right_inj]
    apply Finset.sum_congr rfl
    intro j _
    rw [show start + (j.val + 1) = start + (1 + j.val) by omega]

set_option maxHeartbeats 600000 in
/-- The evaluator uses the same query for all fields and multiplies every
extracted tangent by the corresponding scalar query coordinate. -/
theorem affine_eval (c : Chart) (f : FieldSpec) (fs : List FieldSpec) (arity : fs.length = c.parameters)
    (w : Tensor (FamilyData c f fs)) (q : Tensor (Vec c.parameters)) (σ : Tensor R0) (y : Tensor (Vec 3))
    (i : Fin 3) :
    ((ProfileTime.affine c f fs arity).eval (.cons w (.cons q (.cons σ (.cons y .nil))))).get .here (vecCoord i) =
      ((ProfileTime.evaluate (f.chart c) f.members).eval (.cons (centreData c f fs w) (.cons q (.cons σ (.cons y .nil))))).get .here
        (vecCoord i) +
      ∑ j : Fin fs.length, q (vecCoord (j.cast arity)) *
        ((ProfileTime.evaluate ((fs.get j).chart c) (fs.get j).members).eval (.cons (tangentData c f fs w j)
          (.cons q (.cons σ (.cons y .nil))))).get .here (vecCoord i) := by
  let env := Tuple.cons w (.cons q (.cons σ (.cons y .nil)))
  let a := (fieldAt c f _ (header c)).eval env
  let b := (tangents c _ 0 (header c+FieldSpec.payload f) fs).eval env
  have expand : ((ProfileTime.affine c f fs arity).eval env).get .here (vecCoord i) =
      a.get .here (vecCoord i) + b.get .here (vecCoord i) := by
    rw [affine, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
    exact eval_add a b i
  change ((ProfileTime.affine c f fs arity).eval env).get .here (vecCoord i) = _
  rw [expand]
  dsimp only [a, b, env]
  rw [fieldAt_eval, tangents_eval]
  simp only [Nat.zero_add]
  apply congrArg (fun x => ((ProfileTime.evaluate (f.chart c) f.members).eval
    (.cons (centreData c f fs w) (.cons q (.cons σ (.cons y .nil))))).get .here (vecCoord i) + x)
  apply Finset.sum_congr rfl
  intro j _
  have hj : j.val < c.parameters := arity ▸ j.isLt
  rw [vectorEntry, dite_eq_left hj]
  exact congrArg (fun v : Tuple Tensor [Vec 3] => q (vecCoord (j.cast arity)) * v.get .here (vecCoord i))
    (fieldAt_eval c (fs.get j) (tangentOffset c f fs j.val) w q σ y)


/-- The affine derivative uses the same packed family and parameter weights as
the velocity, with the query fixed during differentiation. -/
theorem affine_hasDerivAt (c : Chart) (f : FieldSpec) (fs : List FieldSpec)
    (arity : fs.length = c.parameters) (w : (affineCertificate c f fs arity).witness)
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) (i : Fin 3) :
    HasDerivAt (fun s => atPoint (ProfileField.affine c f fs arity) w.val q s y i)
      (atPoint (ProfileTime.affine c f fs arity) w.val q σ y i) σ := by
  let V (g : FieldSpec) (v : Tensor (ProfileField.Data (g.chart c) g.members)) (s : ℝ) :=
    atPoint (ProfileField.evaluate (g.chart c) g.members) v q s y i
  let T (g : FieldSpec) (v : Tensor (ProfileField.Data (g.chart c) g.members)) :=
    atPoint (ProfileTime.evaluate (g.chart c) g.members) v q σ y i
  let a := centreData c f fs w.val
  let b (j : Fin fs.length) := tangentData c f fs w.val j
  let weight (j : Fin fs.length) := q (vecCoord (j.cast arity))
  have hd : HasDerivAt (V f a) (T f a) σ :=
    evaluate_hasDerivAt _ _ (centreWitness c f fs arity w) q σ y i
  have hs : HasDerivAt (fun s => ∑ j, weight j * V (fs.get j) (b j) s)
      (∑ j, weight j * T (fs.get j) (b j)) σ := by
    apply HasDerivAt.fun_sum
    intro j _
    exact (evaluate_hasDerivAt _ _ (tangentWitness c f fs arity w j) q σ y i).const_mul _
  have old (s : ℝ) : atPoint (ProfileField.affine c f fs arity) w.val q s y i =
      V f a s + ∑ j, weight j * V (fs.get j) (b j) s :=
    ProfileField.affine_eval c f fs arity w.val q (fun _ => s) (ShiftEnclosure.vectorTensor y) i
  have new : atPoint (ProfileTime.affine c f fs arity) w.val q σ y i =
      T f a + ∑ j, weight j * T (fs.get j) (b j) :=
    affine_eval c f fs arity w.val q (fun _ => σ) (ShiftEnclosure.vectorTensor y) i
  simpa only [old, new] using! hd.fun_add hs

theorem affine_eq_timeDeriv (c : Chart) (f : FieldSpec) (fs : List FieldSpec)
    (arity : fs.length = c.parameters) (w : (affineCertificate c f fs arity).witness)
    (centre : AgreesWithPaper (f.chart c) f.members (centreData c f fs w.val))
    (tangent : ∀ j : Fin fs.length,
      AgreesWithPaper ((fs.get j).chart c) (fs.get j).members (tangentData c f fs w.val j))
    (q : Fin c.parameters → ℝ) (σ : ℝ) (y : Space) (i : Fin 3) :
    let v : Tensor (Vec c.parameters) := fun u => q (u 0)
    atPoint (ProfileTime.affine c f fs arity) w.val v σ y i =
      timeDeriv ((decodeAffine c f fs arity w.val).field q) σ y i := by
  intro v
  have point (s : ℝ) (j : Fin 3) : atPoint (ProfileField.affine c f fs arity) w.val v s y j =
      (decodeAffine c f fs arity w.val).field q s y j :=
    decodeAffine_field_eval c f fs arity w.val centre tangent q s y j
  have slope (j : Fin 3) :
      HasDerivAt (fun s => (decodeAffine c f fs arity w.val).field q s y j)
        (atPoint (ProfileTime.affine c f fs arity) w.val v σ y j) σ := by
    simpa only [point] using affine_hasDerivAt c f fs arity w v σ y j
  exact (congrArg (fun z : Space => z i) (coordinates_hasDerivAt σ _ slope).deriv).symm

end
end AlpogeBuckmaster.Translation.ProfileTime
