import Batteries.Tactic.OpenPrivate
import Auxiliary.AffineFamily

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode
open private FieldSpec.payload fieldMap tangentSum from Certificate.ProfileField
noncomputable section

private def gate (i j : Fin 3) : ℝ := ((if (i.val : ℤ)-j.val = 0 then 1 else 0 : ℤ) : ℝ)

private theorem sum_vector_pair (F : Coord [3] → Coord [3] → ℝ) (i : Fin 3) :
    (∑ u : Coord [3], ∑ v : Coord [3], F u v * gate i (u 0) * gate i (v 0)) =
      F (vecCoord i) (vecCoord i) := by
  simp_rw [sumVector]
  have delta (j : Fin 3) : (i.val : ℤ)-j.val = 0 ↔ i=j := by simp [sub_eq_zero, Fin.ext_iff]
  simp [gate, delta, mul_ite, vecCoord]

private theorem fieldMap_eval (c : Chart) (g : FieldSpec) (offset : ℕ) (w : Tensor (Vec n))
    (q : Tensor (Vec c.parameters)) (σ : Tensor R0) (y : Tensor (Vec 3)) :
    (fieldMap c g offset).eval (.cons w (.cons q (.cons σ (.cons y .nil)))) =
      (evaluate (g.chart c) g.members).eval (.cons
        ((extract c g offset (.here : Slot [Vec n] _)).eval (.cons w .nil))
        (.cons q (.cons σ (.cons y .nil)))) := by
  let project : TensorMap [Vec n,Vec c.parameters,R0,Vec 3]
      [Data (g.chart c) g.members,Vec (g.chart c).parameters,R0,Vec 3] := tensorMap [ww,qq,ss,yy] =>
    letTensor block : Data (g.chart c) g.members := extract c g offset ww;
    yieldTensors [block,qq,ss,yy]
  change ((TensorMap.pipeMaps project (evaluate (g.chart c) g.members)).eval _) = _
  rw [TensorMap.pipeMaps_eval]
  rfl

private theorem eval_add (a b : Tuple Tensor [Vec 3]) (i : Fin 3) :
    let m : TensorMap [Vec 3,Vec 3] [Vec 3] := tensorMap [a,b] =>
      letTensor out : Vec 3 := ∑ᵀ (j) over [a[j] as u,b[j] as v] => u+v;
      yieldTensors [out]
    (m.eval (a.append b)).get .here (vecCoord i) = a.get .here (vecCoord i) + b.get .here (vecCoord i) := by
  cases a with
  | cons A tailA =>
    cases tailA
    cases b with
    | cons B tailB =>
      cases tailB
      exact sum_vector_pair (fun u v => A u + B v) i

private theorem eval_mul_add (c : Tuple Tensor [R0]) (a b : Tuple Tensor [Vec 3]) (i : Fin 3) :
    let m : TensorMap [R0,Vec 3,Vec 3] [Vec 3] := tensorMap [q,a,b] =>
      letTensor out : Vec 3 := ∑ᵀ (j) over [q,a[j] as v,b[j] as z] => q*v+z;
      yieldTensors [out]
    (m.eval ((c.append a).append b)).get .here (vecCoord i) =
      c.get .here (fun e => Fin.elim0 e) * a.get .here (vecCoord i) + b.get .here (vecCoord i) := by
  cases c with
  | cons C tailC =>
    cases tailC
    cases a with
    | cons A tailA =>
      cases tailA
      cases b with
      | cons B tailB =>
        cases tailB
        change (∑ x : Coord [], ∑ j : Coord [3], ∑ k : Coord [3],
          (C x * A j + B k) * gate i (j 0) * gate i (k 0)) = _
        simp_rw [sum_vector_pair]
        have h (x : Coord []) : x = fun e => Fin.elim0 e := by funext e; exact Fin.elim0 e
        conv_lhs => arg 2; ext x; rw [show C x = C (fun e => Fin.elim0 e) from congrArg C (h x)]
        simp [Coord, Tuple.get]

set_option maxHeartbeats 1000000 in
private theorem tangentSum_eval (c : Chart) (gs : List FieldSpec) (start offset : ℕ) (w : Tensor (Vec n))
    (q : Tensor (Vec c.parameters)) (σ : Tensor R0) (y : Tensor (Vec 3)) (i : Fin 3) :
    let env := Tuple.cons w (.cons q (.cons σ (.cons y .nil)))
    ((tangentSum c n start offset gs).eval env).get .here (vecCoord i) =
      ∑ j : Fin gs.length, vectorEntry q (start+j.val) *
        ((fieldMap c (gs.get j) (offset + ((gs.take j.val).map FieldSpec.payload).sum)).eval env).get .here
          (vecCoord i) := by
  induction gs generalizing start offset with
  | nil =>
    dsimp only
    rw [tangentSum]
    change (0 : ℝ) = _
    exact Finset.sum_empty.symm
  | cons g gs ih =>
    let env := Tuple.cons w (.cons q (.cons σ (.cons y .nil)))
    let a := (fieldMap c g offset).eval env
    let b := (tangentSum c n (start+1) (offset+FieldSpec.payload g) gs).eval env
    let coord : TensorMap [Vec n,Vec c.parameters,R0,Vec 3] [R0] := tensorMap [_w,q,_σ,_y] =>
      letTensor u : R0 := ∑ᵀ over [q[j] as v] => δ[j, .integer start]*v;
      yieldTensors [u]
    have coeff : (coord.eval env).get .here (fun e => Fin.elim0 e) = vectorEntry q start :=
      sum_delta_vector q start
    have expand : ((tangentSum c n start offset (g::gs)).eval env).get .here (vecCoord i) =
        vectorEntry q start * a.get .here (vecCoord i) + b.get .here (vecCoord i) := by
      rw [tangentSum, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pairMaps_eval]
      exact (eval_mul_add (coord.eval env) a b i).trans (by rw [coeff])
    change ((tangentSum c n start offset (g::gs)).eval env).get .here (vecCoord i) = _
    rw [expand,
      show b.get .here (vecCoord i) = _ from ih (start+1) (offset+FieldSpec.payload g)]
    change _ = ∑ j : Fin (gs.length+1), vectorEntry q (start+j.val) *
      ((fieldMap c ((g::gs).get j) (offset + (((g::gs).take j.val).map FieldSpec.payload).sum)).eval env).get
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
    ((affine c f fs arity).eval (.cons w (.cons q (.cons σ (.cons y .nil))))).get .here (vecCoord i) =
      ((evaluate (f.chart c) f.members).eval (.cons (centreData c f fs w) (.cons q (.cons σ (.cons y .nil))))).get .here
        (vecCoord i) +
      ∑ j : Fin fs.length, q (vecCoord (j.cast arity)) *
        ((evaluate ((fs.get j).chart c) (fs.get j).members).eval (.cons (tangentData c f fs w j)
          (.cons q (.cons σ (.cons y .nil))))).get .here (vecCoord i) := by
  let env := Tuple.cons w (.cons q (.cons σ (.cons y .nil)))
  let a := (fieldMap c f (header c)).eval env
  let b := (tangentSum c _ 0 (header c+FieldSpec.payload f) fs).eval env
  have expand : ((affine c f fs arity).eval env).get .here (vecCoord i) =
      a.get .here (vecCoord i) + b.get .here (vecCoord i) := by
    rw [affine, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
    exact eval_add a b i
  change ((affine c f fs arity).eval env).get .here (vecCoord i) = _
  rw [expand]
  dsimp only [a, b, env]
  rw [fieldMap_eval, tangentSum_eval]
  simp only [Nat.zero_add]
  apply congrArg (fun x => ((evaluate (f.chart c) f.members).eval
    (.cons (centreData c f fs w) (.cons q (.cons σ (.cons y .nil))))).get .here (vecCoord i) + x)
  apply Finset.sum_congr rfl
  intro j _
  have hj : j.val < c.parameters := arity ▸ j.isLt
  rw [vectorEntry, dite_eq_left hj]
  exact congrArg (fun v : Tuple Tensor [Vec 3] => q (vecCoord (j.cast arity)) * v.get .here (vecCoord i))
    (fieldMap_eval c (fs.get j) (tangentOffset c f fs j.val) w q σ y)

end
end AlpogeBuckmaster.Translation.ProfileField
