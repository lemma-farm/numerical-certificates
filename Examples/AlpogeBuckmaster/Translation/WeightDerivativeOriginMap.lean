import Certificate.WeightDerivativeOriginMap
import Translation.WeightDerivativeOriginEvaluation
import Translation.ChartStepLookup

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open Breakdown Breakdown.CellCert.GivenFields
open NumericalCertificates RealNode ComplexNode Splines PlaneJoins
open TensorMap (pipeMaps_eval pairMaps_eval)
open private originArgs originSlopeTable originChartLength originSlopeNorm
  from Certificate.WeightDerivativeOriginMap
open private radialSlice tablePolynomial from Translation.WeightDerivativeTables
open private unit_coord from Translation.WeightDerivativeOriginEvaluation
noncomputable section

private def originPower (decay p : ℕ) : ℝ :=
  (if p = 1 then 1 else 0) - (decay : ℝ) * (if p = 0 then 1 else 0)

private def originColumn (c : Tensor (Coeffs nt nx dt dx)) (decay j : ℕ) : ℝ :=
  if hi : 0 < nt then if hj : j < nx then
    ∑ p : Fin (dt+1), ∑ q : Fin (dx+1),
      originPower decay p.val * (c (coeffCoord ⟨0,hi⟩ ⟨j,hj⟩ p q)).re
  else 0 else 0

private theorem radialPower_first (p : ℕ) :
    ((ScalarJet.coordinate 0).pow p).first 0 (unitVector 0) =
      if p = 1 then 1 else 0 := by
  induction p with
  | zero => simp [ScalarJet.pow,ScalarJet.constant]
  | succ p ih =>
    simp only [ScalarJet.pow,ScalarJet.mul,ScalarJet.pow_value,ScalarJet.coordinate,PiLp.zero_apply,
      unit_coord,ite_true,mul_zero,mul_one,zero_add]
    cases p <;> simp

private theorem constantPower_first (x : ℝ) (q : ℕ) :
    ((ScalarJet.constant x).pow q).first 0 (unitVector 0) = 0 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change ((ScalarJet.constant x).pow q).first 0 (unitVector 0) * x +
      ((ScalarJet.constant x).pow q).value 0 * 0 = 0
    rw [ih,zero_mul,mul_zero,add_zero]

private theorem decayPower_first (d : ℕ) :
    (((ScalarJet.constant 1).add ((ScalarJet.constant (-1)).mul
      (ScalarJet.coordinate 0))).pow d).first 0 (unitVector 0) = -(d : ℝ) := by
  induction d with
  | zero => simp [ScalarJet.pow,ScalarJet.constant]
  | succ d ih =>
    rw [ScalarJet.pow]
    change (((ScalarJet.constant 1).add ((ScalarJet.constant (-1)).mul
      (ScalarJet.coordinate 0))).pow d).first 0 (unitVector 0) * _ +
      (((ScalarJet.constant 1).add ((ScalarJet.constant (-1)).mul
        (ScalarJet.coordinate 0))).pow d).value 0 * _ = _
    rw [ih]
    simp only [ScalarJet.pow_value,ScalarJet.add,ScalarJet.mul,ScalarJet.constant,
      ScalarJet.coordinate,PiLp.zero_apply,unit_coord,ite_true,mul_zero,add_zero,zero_mul,
      zero_add,one_pow,mul_one,one_mul,Nat.cast_succ]
    ring

private theorem radialSlice_first (c : Tensor (Coeffs nt nx dt dx)) (d j : ℕ) :
    (radialSlice d c 0 j 1).first 0 (unitVector 0) = originColumn c d j := by
  have zeroPower (p : ℕ) : (0 : ℝ)^p = if p = 0 then 1 else 0 := by
    by_cases h : p = 0 <;> simp [h]
  let t := ScalarJet.coordinate 0
  let D := ((ScalarJet.constant 1).add ((ScalarJet.constant (-1)).mul t)).pow d
  let A := tablePolynomial c 0 j t (ScalarJet.constant 1)
  change D.first 0 (unitVector 0) * A.value 0 + D.value 0 * A.first 0 (unitVector 0) = _
  have hd : D.first 0 (unitVector 0) = -(d : ℝ) := decayPower_first d
  have hdv : D.value 0 = 1 := by
    simp [D,t,ScalarJet.add,ScalarJet.mul,ScalarJet.constant,ScalarJet.coordinate]
  rw [hd,hdv,one_mul]
  by_cases hi : 0 < nt <;> by_cases hj : j < nx
  all_goals
    simp only [A,t,tablePolynomial,hi,hj,dite_true,dite_false,ScalarJet.sum,ScalarJet.mul,
      radialPower_first,constantPower_first,ScalarJet.pow_value]
    simp only [ScalarJet.coordinate,ScalarJet.constant,PiLp.zero_apply,one_pow,zeroPower,
      zero_mul,mul_zero,mul_one,add_zero,zero_add,originColumn,hi,hj,dite_true,dite_false]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  unfold originPower
  ring

private theorem sum_origin_coeffs (f : Coord [nt,nx,dt+1,dx+1] → ℝ) :
    ∑ u, f u = ∑ i : Fin nt, ∑ j : Fin nx, ∑ p : Fin (dt+1), ∑ q : Fin (dx+1),
      f (coeffCoord i j p q) := by
  rw [sum_coord_cons]
  simp_rw [sum_coord_cons (s := [dt+1,dx+1]),sumMatrix]
  rfl

private theorem gate_real (i j : ℕ) : gate (k := .real) i j = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [gate, sub_eq_zero, h]

private theorem originSlopeTable_eval (c : Tensor (Coeffs nt nx dt dx)) (k : Tensor (Vec (nx+1)))
    (d : ℕ) :
    (originSlopeTable nt nx dt dx d).eval (.cons c (.cons k .nil)) =
      .cons (fun _ => 0) (.cons k (.cons (fun ij => originColumn c d (ij 1).val)
        (.cons (fun _ => 0) (.cons (fun _ => 1) .nil)))) := by
  let f : Tensor (Mat 1 nx) := fun ij =>
    ∑ u : Coord [nt,nx,dt+1,dx+1], gate (k := .real) (u 0).val 0 *
      gate (k := .real) (ij 1).val (u 1).val *
      (gate (k := .real) (u 2).val 1 - (d : ℝ) * gate (k := .real) (u 2).val 0) * (c u).re
  change Tuple.cons (F := Tensor) (a := Vec 2) (fun _ => 0)
    (.cons k (.cons f (.cons (a := R0) (fun _ => 0) (.cons (a := R0) (fun _ => 1) .nil)))) = _
  have hf (ij : Coord [1,nx]) : f ij = originColumn c d (ij 1).val := by
    dsimp only [f]
    rw [sum_origin_coeffs]
    let column : Fin nx := ij 1
    change (∑ i : Fin nt, ∑ j : Fin nx, ∑ p : Fin (dt+1), ∑ q : Fin (dx+1),
      gate (k := .real) i.val 0 * gate (k := .real) column.val j.val *
        (gate (k := .real) p.val 1 - (d : ℝ) * gate (k := .real) p.val 0) *
        (c (coeffCoord i j p q)).re) = originColumn c d column.val
    simp only [gate_real,originColumn,originPower]
    by_cases h : 0 < nt
    · rw [dite_eq_left h, dite_eq_left column.isLt, Finset.sum_eq_single (⟨0,h⟩ : Fin nt)]
      · rw [Finset.sum_eq_single column]
        · simp
        · intro j _ hj
          simp [show ¬ column.val = j.val from fun e => hj (Fin.ext e.symm)]
        · simp
      · intro i _ hn
        simp [show ¬ i.val = 0 from fun e => hn (Fin.ext e)]
      · simp
    · rw [dite_eq_right h]
      have : IsEmpty (Fin nt) := ⟨fun i => h (Nat.zero_lt_of_lt i.isLt)⟩
      simp
  rw [funext hf]

private theorem originArgs_eval (s : ScalarBlock width) (w : Tensor (CVec width)) (y : Tensor (Vec 3)) :
    let b := scalarTables s w
    (originArgs s).eval (.cons w (.cons y .nil)) =
      .cons (b.get (.next (.next (.next .here)))) (.cons (b.get (.next .here)) .nil) := by
  intro b
  unfold originArgs
  rw [pipeMaps_eval,pipeMaps_eval]
  rfl

private theorem originLength_eval (length : Fin width) (w : Tensor (CVec width)) (y : Tensor (Vec 3)) :
    (originChartLength length).eval (.cons w (.cons y .nil)) =
      .cons (fun _ => (w (vecCoord length)).re) .nil := by
  let L := (CellRows.endpoint (.here : Slot [CVec width] _) length.val).eval (.cons w .nil)
  change Tuple.cons (F := Tensor) (a := R0) L .nil = _
  exact congrArg (fun f : Tensor R0 => Tuple.cons f .nil)
    (funext (CellRows.endpoint_eval (.here : Slot [CVec width] _) (.cons w .nil) length))

private theorem originSlopeNorm_eval (s L : ℝ) :
    originSlopeNorm.eval (.cons (fun _ => s) (.cons (fun _ => L) .nil)) =
      .cons (fun _ => |s/L|) .nil := by
  change Tuple.cons (F := Tensor) (a := R0)
    (fun _ => ∑ _ : Coord [], ∑ _ : Coord [], Real.sqrt ((s/L)^2)) .nil = _
  simp [Coord, Real.sqrt_sq_eq_abs]

/-- The origin-only evaluator agrees with the packed gradient bound's
origin branch for arbitrary coefficient tables. -/
theorem packedOriginGradientBoundMap_eval (length : Fin width) (s : ScalarBlock width)
    (decay : ℕ) (w : Tensor (CVec width)) (y : Space) (P : ChartParams)
    (hL : P.L0 = (w (vecCoord length)).re) :
    (packedOriginGradientBoundMap length s decay).eval (.cons w (.cons (fun q => y (q 0)) .nil)) =
      .cons (fun _ => packedOriginGradientBound P s w decay) .nil := by
  let b := scalarTables s w
  let c := b.get (.next (.next (.next .here)))
  let x := b.get (.next .here)
  let j := cellIndex (List.ofFn (x ∘ vecCoord)) 1
  let values : Tensor (Mat 1 s.upper) := fun ij => originColumn c decay (ij 1).val
  have selector :
      (stepLookup 1 s.upper).eval (.cons (fun _ => 0) (.cons x (.cons values
        (.cons (fun _ => 0) (.cons (fun _ => 1) .nil))))) =
        .cons (fun _ => originColumn c decay j) .nil := by
    generalize h : (stepLookup 1 s.upper).eval _ = out
    cases out with | cons a tail =>
    cases tail
    apply congrArg (fun f : Tensor R0 => Tuple.cons f .nil)
    funext o
    have eval := stepLookup_eval (fun _ => 0) x values 0 1 o
    rw [h] at eval
    change a o = _ at eval
    rw [eval]
    have zero : cellIndex (List.ofFn ((fun _ : Coord [2] => (0 : ℝ)) ∘ vecCoord)) 0 = 0 := by
      simp [cellIndex,List.ofFn_succ]
    rw [zero]
    change stepMatrixValue values 0 j = _
    by_cases hj : j < s.upper
    · simp only [stepMatrixValue, hj, zero_lt_one, dite_true, values]
      rfl
    · simp [stepMatrixValue,hj,originColumn]
  have target : packedOriginGradientBound P s w decay = |originColumn c decay j/P.L0| := by
    unfold packedOriginGradientBound
    rw [scalar_decode_eq s w decay]
    change |(radialSlice decay c 0 j 1).first 0 (unitVector 0)/P.L0| = _
    rw [radialSlice_first]
  unfold packedOriginGradientBoundMap
  rw [pipeMaps_eval,pairMaps_eval,pipeMaps_eval,pipeMaps_eval,
    originArgs_eval,originSlopeTable_eval,originLength_eval]
  change originSlopeNorm.eval
    (((stepLookup 1 s.upper).eval (.cons (fun _ => 0) (.cons x (.cons values
      (.cons (fun _ => 0) (.cons (fun _ => 1) .nil)))))).append
      (.cons (fun _ => (w (vecCoord length)).re) .nil)) = _
  rw [selector]
  change originSlopeNorm.eval (.cons (fun _ => originColumn c decay j)
    (.cons (fun _ => (w (vecCoord length)).re) .nil)) = _
  rw [originSlopeNorm_eval, target, hL]

end
end AlpogeBuckmaster.Translation.WeightEnclosure
