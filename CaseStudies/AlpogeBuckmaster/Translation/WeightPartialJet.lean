import Certificate.WeightPartialJet
import Translation.WeightDerivativeTables
import Auxiliary.HalfJoinResiduals
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open Breakdown
open Breakdown.CellCert.GivenFields (ChartParams)
open NumericalCertificates RealNode ComplexNode PlaneJoins Splines
open private weightedPower weightPartial partialMap from Certificate.WeightPartialJet
open private derivativeAt_eval from Auxiliary.HalfJoinResiduals
open private tablePolynomial radialSlice from Translation.WeightDerivativeTables
noncomputable section

private def weightedPowerValue (d p o : ℕ) (t : ℝ) : ℝ :=
  let a := jetValue 0 d (1-t)
  let b := jetValue 1 d (1-t)
  let c := jetValue 2 d (1-t)
  match o with
  | 0 => a * jetValue 0 p t
  | 1 => a * jetValue 1 p t - b * jetValue 0 p t
  | _ => a * jetValue 2 p t - 2*b*jetValue 1 p t + c*jetValue 0 p t

/-- The same six chart partials directly as coefficient sums. -/
def weightChartPartial (c : Tensor (Coeffs nt nx dt dx)) (i : Fin nt) (j : Fin nx)
    (decay ot ox : ℕ) (t x : ℝ) : ℝ :=
  ∑ p : Fin (dt+1), ∑ q : Fin (dx+1),
    (c (coeffCoord i j p q)).re * (weightedPowerValue decay p.val ot t * jetValue ox q.val x)

private theorem weightedPower_eval {V : Kind → Type} (env : ∀ {k}, V k → Scalar k)
    (p : Expr V .int) (t : Expr V .real) (d m o : ℕ) (hp : p.eval env = (m : ℤ)) :
    (weightedPower d o p t).eval env = weightedPowerValue d m o (t.eval env) := by
  rcases o with _ | _ | o
  · change (derivativeAt (.integer d) 0 (1-t)).eval env * (derivativeAt p 0 t).eval env = _
    rw [derivativeAt_eval _ _ _ d _ rfl, derivativeAt_eval _ _ _ m _ hp]
    rfl
  · change (derivativeAt (.integer d) 0 (1-t)).eval env * (derivativeAt p 1 t).eval env -
      (derivativeAt (.integer d) 1 (1-t)).eval env * (derivativeAt p 0 t).eval env = _
    rw [derivativeAt_eval _ _ _ d _ rfl, derivativeAt_eval _ _ _ m _ hp,
      derivativeAt_eval _ _ _ d _ rfl, derivativeAt_eval _ _ _ m _ hp]
    rfl
  · change (derivativeAt (.integer d) 0 (1-t)).eval env * (derivativeAt p 2 t).eval env -
      (2 : Expr V .real).eval env * (derivativeAt (.integer d) 1 (1-t)).eval env *
        (derivativeAt p 1 t).eval env +
      (derivativeAt (.integer d) 2 (1-t)).eval env * (derivativeAt p 0 t).eval env = _
    rw [derivativeAt_eval _ _ _ d _ rfl, derivativeAt_eval _ _ _ m _ hp,
      derivativeAt_eval _ _ _ d _ rfl, derivativeAt_eval _ _ _ m _ hp,
      derivativeAt_eval _ _ _ d _ rfl, derivativeAt_eval _ _ _ m _ hp]
    rfl

private theorem weightPartial_eval (c : Slot Γ (Coeffs nt nx dt dx)) (t x : Slot Γ R0)
    (i : Fin nt) (j : Fin nx) (d ot ox : ℕ) (env : Tuple Tensor Γ) (o : Coord []) :
    (weightPartial c t x i j d ot ox).eval env o =
      weightChartPartial (env.get c) i j d ot ox (env.get t o) (env.get x o) := by
  let term (u : Coord [nt,nx,dt+1,dx+1]) (a b : Coord []) : ℝ :=
    gate (k := .real) (u 0).val i.val * gate (k := .real) (u 1).val j.val *
      (env.get c u).re * (weightedPowerValue d (u 2).val ot (env.get t a) *
        jetValue ox (u 3).val (env.get x b))
  trans ∑ u, ∑ a, ∑ b, term u a b
  · change (∑ u : Coord [nt,nx,dt+1,dx+1], ∑ a : Coord [], ∑ b : Coord [], _) = _
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    change gate (k := .real) (u 0).val i.val * gate (k := .real) (u 1).val j.val *
      (env.get c u).re * ((weightedPower d ot _ _).eval _ * (derivativeAt _ ox _).eval _) =
      term u a b
    rw [weightedPower_eval _ _ _ d (u 2).val ot rfl,
      derivativeAt_eval _ _ _ (u 3).val ox rfl]
    rfl
  · have scalar (a : Coord []) : a = o := funext fun z => Fin.elim0 z
    have sumScalar (g : Coord [] → ℝ) : ∑ a, g a = g o := by
      simpa only [scalar] using (show (∑ _ : Coord [], g o) = g o by simp [Coord])
    simp only [sumScalar,term,weightChartPartial]
    rw [sum_coord_cons]
    simp_rw [sum_coord_cons (s := [dt+1,dx+1]),sumMatrix]
    have mask {n : ℕ} (a b : Fin n) :
        gate (k := .real) a.val b.val = if a = b then 1 else 0 := by
      by_cases h : a = b
      · simp [h,gate]
      · have ne : a.val ≠ b.val := fun eq => h (Fin.ext eq)
        simp [h,gate,sub_eq_zero,ne]
    change (∑ l : Fin nt, ∑ m : Fin nx, ∑ p : Fin (dt+1), ∑ q : Fin (dx+1),
      gate (k := .real) l.val i.val * gate (k := .real) m.val j.val *
        (env.get c (coeffCoord l m p q)).re *
        (weightedPowerValue d p.val ot (env.get t o) * jetValue ox q.val (env.get x o))) = _
    simp only [mask,ite_mul,one_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]

private theorem partialMap_eval (c : Tensor (Coeffs nt nx dt dx)) (i : Fin nt) (j : Fin nx)
    (d ot ox : ℕ) (t x : ℝ) :
    (partialMap d ot ox i j).eval (.cons c (.cons (fun _ => t) (.cons (fun _ => x) .nil))) =
      .cons (fun _ => weightChartPartial c i j d ot ox t x) .nil := by
  let env : Tuple Tensor [Coeffs nt nx dt dx,R0,R0] :=
    .cons c (.cons (fun _ => t) (.cons (fun _ => x) .nil))
  change Tuple.cons (F := Tensor) (a := R0)
    ((weightPartial .here (.next .here) (.next (.next .here)) i j d ot ox).eval env) .nil = _
  congr 1
  funext o
  exact weightPartial_eval _ _ _ i j d ot ox env o

theorem weightPartialJet_eval (c : Tensor (Coeffs nt nx dt dx)) (i : Fin nt) (j : Fin nx)
    (d : ℕ) (t x : ℝ) :
    let f (ot ox : ℕ) : Tensor R0 := fun _ => weightChartPartial c i j d ot ox t x
    (weightPartialJet d i j).eval (.cons c (.cons (fun _ => t) (.cons (fun _ => x) .nil))) =
      .cons (f 0 0) (.cons (f 1 0) (.cons (f 0 1) (.cons (f 2 0) (.cons (f 1 1) (.cons (f 0 2) .nil))))) := by
  simp only [weightPartialJet,TensorMap.pairMaps_eval,partialMap_eval,Tuple.append]

private theorem pow_first (A : ScalarJet) (n : ℕ) (y u : Space) :
    (A.pow n).first y u = jetValue 1 n (A.value y) * A.first y u := by
  induction n with
  | zero => simp [ScalarJet.pow,ScalarJet.constant,jetValue]
  | succ n ih =>
    simp only [ScalarJet.pow,ScalarJet.mul,ih,ScalarJet.pow_value,jetValue,Nat.descFactorial_one,
      Nat.succ_sub_one,Nat.cast_succ]
    by_cases h : n = 0
    · subst n
      simp
    · have fold := pow_succ (A.value y) (n-1)
      rw [show n-1+1=n by omega] at fold
      rw [fold]
      ring

private theorem pow_second (A : ScalarJet) (n : ℕ) (y u v : Space) :
    (A.pow n).second y u v = jetValue 2 n (A.value y)*A.first y u*A.first y v +
      jetValue 1 n (A.value y)*A.second y u v := by
  induction n with
  | zero => simp [ScalarJet.pow,ScalarJet.constant,jetValue]
  | succ n ih =>
    simp only [ScalarJet.pow,ScalarJet.mul,ih,pow_first,ScalarJet.pow_value,jetValue,
      Nat.descFactorial_one,Nat.cast_descFactorial_two,Nat.succ_sub_one,Nat.cast_succ]
    rcases n with _ | _ | n
    · simp
    · norm_num
      ring
    · simp only [add_mul,mul_assoc,Nat.succ_sub_succ_eq_sub,Nat.cast_succ]
      simp only [Nat.sub_zero,pow_succ]
      ring

private def decayJet (d : ℕ) (A : ScalarJet) : ScalarJet :=
  ((ScalarJet.constant 1).add ((ScalarJet.constant (-1)).mul A)).pow d

private theorem decay_value (d : ℕ) (A : ScalarJet) (y : Space) :
    (decayJet d A).value y = jetValue 0 d (1-A.value y) := by
  simp [decayJet,ScalarJet.add,ScalarJet.mul,ScalarJet.constant,jetValue,sub_eq_add_neg]

private theorem decay_first (d : ℕ) (A : ScalarJet) (y u : Space) :
    (decayJet d A).first y u = -jetValue 1 d (1-A.value y) * A.first y u := by
  rw [decayJet,pow_first]
  simp [ScalarJet.add,ScalarJet.mul,ScalarJet.constant,sub_eq_add_neg,mul_neg]

private theorem decay_second (d : ℕ) (A : ScalarJet) (y u v : Space) :
    (decayJet d A).second y u v = jetValue 2 d (1-A.value y) * A.first y u * A.first y v -
      jetValue 1 d (1-A.value y)*A.second y u v := by
  rw [decayJet,pow_second]
  simp [ScalarJet.add,ScalarJet.mul,ScalarJet.constant,sub_eq_add_neg,mul_neg]

private theorem pow_value_jet (A : ScalarJet) (n : ℕ) (y : Space) :
    (A.pow n).value y = jetValue 0 n (A.value y) := by
  simp [jetValue]

private def weightedTable (A B : ScalarJet) (c : Tensor (Coeffs nt nx dt dx))
    (i : Fin nt) (j : Fin nx) (decay : ℕ) : ScalarJet :=
  (decayJet decay A).mul (tablePolynomial c i.val j.val A B)

private theorem weightedTable_value (A B : ScalarJet) (c : Tensor (Coeffs nt nx dt dx))
    (i : Fin nt) (j : Fin nx) (d : ℕ) (y : Space) :
    (weightedTable A B c i j d).value y =
      weightChartPartial c i j d 0 0 (A.value y) (B.value y) := by
  simp only [weightedTable,tablePolynomial,i.isLt,j.isLt,dite_true,ScalarJet.mul,ScalarJet.sum,
    ScalarJet.constant,decay_value,pow_value_jet,weightChartPartial,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [weightedPowerValue]
  ring

private theorem weightedTable_first (A B : ScalarJet) (c : Tensor (Coeffs nt nx dt dx))
    (i : Fin nt) (j : Fin nx) (d : ℕ) (y u : Space) :
    let f (ot ox : ℕ) := weightChartPartial c i j d ot ox (A.value y) (B.value y)
    (weightedTable A B c i j d).first y u = f 1 0*A.first y u+f 0 1*B.first y u := by
  intro f
  simp only [f,weightedTable,tablePolynomial,i.isLt,j.isLt,dite_true,ScalarJet.mul,ScalarJet.sum,
    ScalarJet.constant,decay_value,decay_first,pow_value_jet,pow_first,weightChartPartial,
    Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [weightedPowerValue]
  ring

private theorem weightedTable_second (A B : ScalarJet) (c : Tensor (Coeffs nt nx dt dx))
    (i : Fin nt) (j : Fin nx) (d : ℕ) (y u v : Space) :
    let f (ot ox : ℕ) := weightChartPartial c i j d ot ox (A.value y) (B.value y)
    (weightedTable A B c i j d).second y u v =
      f 2 0*A.first y u*A.first y v +
      f 1 1*(A.first y u*B.first y v+B.first y u*A.first y v) +
      f 0 2*B.first y u*B.first y v + f 1 0*A.second y u v + f 0 1*B.second y u v := by
  intro f
  simp only [f,weightedTable,tablePolynomial,i.isLt,j.isLt,dite_true,ScalarJet.mul,ScalarJet.sum,
    ScalarJet.constant,decay_value,decay_first,decay_second,pow_value_jet,pow_first,pow_second,
    weightChartPartial,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [weightedPowerValue]
  ring

theorem tableCell_partial_value (P : ChartParams) (d : ℕ) (upper : Bool)
    (c : Tensor (Coeffs nt nx dt dx)) (i : Fin nt) (j : Fin nx) (y : Space) :
    (tableCell P d upper c i.val j.val).value y =
      weightChartPartial c i j d 0 0 ((radialJet P).value y) ((heightJet upper).value y) :=
  weightedTable_value _ _ c i j d y

theorem tableCell_partial_first (P : ChartParams) (d : ℕ) (upper : Bool)
    (c : Tensor (Coeffs nt nx dt dx)) (i : Fin nt) (j : Fin nx) (y u : Space) :
    let A := radialJet P
    let B := heightJet upper
    let f (ot ox : ℕ) := weightChartPartial c i j d ot ox (A.value y) (B.value y)
    (tableCell P d upper c i.val j.val).first y u = f 1 0*A.first y u+f 0 1*B.first y u :=
  weightedTable_first _ _ c i j d y u

theorem tableCell_partial_second (P : ChartParams) (d : ℕ) (upper : Bool)
    (c : Tensor (Coeffs nt nx dt dx)) (i : Fin nt) (j : Fin nx) (y u v : Space) :
    let A := radialJet P
    let B := heightJet upper
    let f (ot ox : ℕ) := weightChartPartial c i j d ot ox (A.value y) (B.value y)
    (tableCell P d upper c i.val j.val).second y u v =
      f 2 0*A.first y u*A.first y v +
      f 1 1*(A.first y u*B.first y v+B.first y u*A.first y v) +
      f 0 2*B.first y u*B.first y v + f 1 0*A.second y u v + f 0 1*B.second y u v :=
  weightedTable_second _ _ c i j d y u v

theorem radialSlice_partial_first (d : ℕ) (c : Tensor (Coeffs nt nx dt dx))
    (i : Fin nt) (j : Fin nx) (x : ℝ) :
    (radialSlice d c i.val j.val x).first 0 (unitVector 0) =
      weightChartPartial c i j d 1 0 0 x := by
  change (weightedTable (ScalarJet.coordinate 0) (ScalarJet.constant x) c i j d).first 0 (unitVector 0) = _
  rw [weightedTable_first]
  simp [ScalarJet.coordinate,ScalarJet.constant,unitVector]

end
end AlpogeBuckmaster.Translation.WeightEnclosure
