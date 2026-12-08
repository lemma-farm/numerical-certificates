import Certificate.VelocityFrameHessian
import Translation.VelocityFrameHessian
import Auxiliary.VelocityProduct
import Auxiliary.Displacement

namespace AlpogeBuckmaster.Translation.VelocityChart

open NumericalCertificates RealNode Breakdown
open VelocityProduct (Jet frameTensor)
open ComplexNode.CoordinateEvaluation
open private dot radiusReciprocalJet radialVectorJet coordinate frameColumn oneFrame polarValue
  firstProduct polarFirst polarMixed liftRadialFrame
  from Certificate.VelocityFrameHessian

noncomputable section

def frameInputs (y v w : Space) : Tuple Tensor [Vec 3,Vec 3,Vec 3] :=
  .cons (ShiftEnclosure.vectorTensor y)
    (.cons (ShiftEnclosure.vectorTensor v) (.cons (ShiftEnclosure.vectorTensor w) .nil))

private def scalarJetTensor (J : Jet ℝ) : Tuple Tensor [R0,R0,R0,R0] :=
  .cons (fun _ => J.value) (.cons (fun _ => J.firstV)
    (.cons (fun _ => J.firstW) (.cons (fun _ => J.mixed) .nil)))

private def radialJetTensor (a : Fin 3 → Jet ℝ) : Tuple Tensor [Vec 3,Vec 3,Vec 3,Vec 3] :=
  .cons (fun u => (a (u 0)).value) (.cons (fun u => (a (u 0)).firstV)
    (.cons (fun u => (a (u 0)).firstW) (.cons (fun u => (a (u 0)).mixed) .nil)))

private theorem dot_eval (s t : Slot Γ (Vec 3)) (e : Tuple Tensor Γ)
    (x y : Space) (hs : ∀ u, e.get s u = x (u 0)) (ht : ∀ u, e.get t u = y (u 0))
    (a : Coord []) : (dot s t).eval e a = inner ℝ x y := by
  change (∑ u : Coord [3], ∑ v : Coord [3],
    e.get s u * e.get t v * (gate (u 0) (axis v) : ℝ)) = _
  simp_rw [sum_gate_vec, sumVector]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hs, ht, RCLike.inner_apply]
  exact mul_comm _ _

private theorem reciprocal_eval (y v w : Space) :
    radiusReciprocalJet.eval (frameInputs y v w) = scalarJetTensor (reciprocalAt y v w) := by
  let e := frameInputs y v w
  let square := (ShiftEnclosure.normSq (.here : Slot [Vec 3,Vec 3,Vec 3] _)).eval e
  let R : Tensor R0 := fun _ => ∑ a : Coord [], Real.sqrt (square a)
  let yv := (dot (.here : Slot [Vec 3,Vec 3,Vec 3] _) (.next .here)).eval e
  let yw := (dot (.here : Slot [Vec 3,Vec 3,Vec 3] _) (.next (.next .here))).eval e
  let vw := (dot (.next .here : Slot [Vec 3,Vec 3,Vec 3] _) (.next (.next .here))).eval e
  have hR : R = fun _ => ‖y‖ := by
    funext u
    change (∑ a : Coord [], Real.sqrt (square a)) = _
    have hs (a : Coord []) : square a = ‖y‖^2 :=
      ShiftEnclosure.normSq_eval (.here : Slot [Vec 3,Vec 3,Vec 3] _) e y (fun _ => rfl) a
    simp_rw [hs, Real.sqrt_sq (norm_nonneg _), sum_scalar]
  have hyv : yv = fun _ => inner ℝ y v := funext (dot_eval _ _ _ y v (fun _ => rfl) (fun _ => rfl))
  have hyw : yw = fun _ => inner ℝ y w := funext (dot_eval _ _ _ y w (fun _ => rfl) (fun _ => rfl))
  have hvw : vw = fun _ => inner ℝ v w := funext (dot_eval _ _ _ v w (fun _ => rfl) (fun _ => rfl))
  change (Tuple.cons (fun _ => ∑ a : Coord [], 1 / R a)
    (.cons (fun _ => ∑ b : Coord [], ∑ a : Coord [], -yv b / (R a)^3)
      (.cons (fun _ => ∑ b : Coord [], ∑ a : Coord [], -yw b / (R a)^3)
        (.cons (fun _ => ∑ b : Coord [], ∑ c : Coord [], ∑ d : Coord [], ∑ a : Coord [],
          (3 * yv b * yw c / (R a)^5 - vw d / (R a)^3)) .nil))) : Tuple Tensor [R0,R0,R0,R0]) = _
  rw [hR, hyv, hyw, hvw]
  simp only [sum_scalar, scalarJetTensor, reciprocalAt]

private theorem radialVector_eval (y v w : Space) :
    radialVectorJet.eval ((frameInputs y v w).append (scalarJetTensor (reciprocalAt y v w))) =
      radialJetTensor (unitAt y v w) := by
  let q := reciprocalAt y v w
  change (Tuple.cons (fun a => ∑ i : Coord [3], ∑ _ : Coord [], y (i 0) * q.value *
      (gate (a 0) (axis i) : ℝ))
    (.cons (fun a => ∑ i : Coord [3], ∑ j : Coord [3], ∑ _ : Coord [], ∑ _ : Coord [],
      (v (j 0) * q.value+y (i 0)*q.firstV) * (gate (a 0) (axis i) : ℝ) * (gate (a 0) (axis j) : ℝ))
    (.cons (fun a => ∑ i : Coord [3], ∑ j : Coord [3], ∑ _ : Coord [], ∑ _ : Coord [],
      (w (j 0) * q.value+y (i 0)*q.firstW) * (gate (a 0) (axis i) : ℝ) * (gate (a 0) (axis j) : ℝ))
    (.cons (fun a => ∑ i : Coord [3], ∑ j : Coord [3], ∑ l : Coord [3],
        ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
      (v (j 0)*q.firstW+w (l 0)*q.firstV+y (i 0)*q.mixed) *
      (gate (a 0) (axis i) : ℝ) * (gate (a 0) (axis j) : ℝ) * (gate (a 0) (axis l) : ℝ))
      .nil))) : Tuple Tensor [Vec 3,Vec 3,Vec 3,Vec 3]) = _
  simp only [sum_scalar, sum_gate_vec, radialJetTensor, unitAt]
  rfl

private theorem coordinate_eval (s : Slot Γ (Vec 3)) (e : Tuple Tensor Γ)
    (j : Fin 3) (a : Coord []) : (coordinate s j).eval e a = e.get s (vecCoord j) := by
  change (∑ u : Coord [3], e.get s u * (gate (axis u) j : ℝ)) = _
  have symm (i j : Fin 3) : gate i j = gate j i := by simp only [gate_eq, eq_comm]
  simp only [symm (axis _) j, sum_gate_vec]

private def column (a p : Fin 3 → ℝ) (origin : ℤ) (i j : Fin 3) : ℝ :=
  ![a i, p i - if i = 2 then (origin : ℝ) else 0, ![-a 1, a 0, 0] i] j

private theorem frameColumn_eval (a p : Slot Γ (Vec 3)) (a0 a1 : Slot Γ R0)
    (e : Tuple Tensor Γ) (origin : ℤ) (h0 : ∀ u, e.get a0 u = e.get a (vecCoord 0))
    (h1 : ∀ u, e.get a1 u = e.get a (vecCoord 1)) (i j : Fin 3) :
    (frameColumn a p a0 a1 origin).eval e (pairCoord i j) =
      column (fun k => e.get a (vecCoord k)) (fun k => e.get p (vecCoord k)) origin i j := by
  let f := fun u v : Coord [3] => (gate j 0 : ℝ)*e.get a u +
    (gate j 1 : ℝ)*(e.get p v-(origin : ℝ)*(gate i 2 : ℝ)) +
    (gate j 2 : ℝ)*(-(gate i 0 : ℝ)*e.get a (vecCoord 1)+(gate i 1 : ℝ)*e.get a (vecCoord 0))
  trans ∑ u : Coord [3], ∑ _ : Coord [], ∑ _ : Coord [], ∑ v : Coord [3],
    f u v * (gate i (axis u) : ℝ) * (gate i (axis v) : ℝ)
  · change (∑ u : Coord [3], ∑ x : Coord [], ∑ y : Coord [], ∑ v : Coord [3],
      ((gate j 0 : ℝ)*e.get a u +
        (gate j 1 : ℝ)*(e.get p v-(origin : ℝ)*(gate i 2 : ℝ)) +
        (gate j 2 : ℝ)*(-(gate i 0 : ℝ)*e.get a1 y+(gate i 1 : ℝ)*e.get a0 x)) *
        (gate i (axis u) : ℝ) * (gate i (axis v) : ℝ)) = _
    simp only [h0, h1, f]
  · simp only [sum_scalar, sum_gate_vec]
    fin_cases i <;> fin_cases j <;> norm_num [f, gate_eq, column, Fin.reduceFinMk]

private theorem oneFrame_eval (a p : Tensor (Vec 3)) (origin : ℤ) :
    (oneFrame origin).eval (.cons a (.cons p .nil)) =
      .cons (fun u => column (fun i => a (vecCoord i)) (fun i => p (vecCoord i)) origin (u 0) (u 1)) .nil := by
  let e : Tuple Tensor [Vec 3,Vec 3] := .cons a (.cons p .nil)
  let a0 := (coordinate (.here : Slot [Vec 3,Vec 3] _) 0).eval e
  let a1 := (coordinate (.next .here : Slot [R0,Vec 3,Vec 3] _) 1).eval (.cons a0 e)
  let f := (frameColumn (.next (.next .here)) (.next (.next (.next .here)))
    (.next .here) .here origin).eval (.cons a1 (.cons a0 e))
  change (Tuple.cons f .nil : Tuple Tensor [VelocityProduct.Frame]) = _
  congr 1
  funext u
  have h (u : Coord [3,3]) : pairCoord (u 0) (u 1) = u := by
    funext k
    exact Fin.cases rfl (fun k => Fin.cases rfl (fun k => Fin.elim0 k) k) k
  trans f (pairCoord (u 0) (u 1))
  · rw [h]
  · refine frameColumn_eval (.next (.next .here)) (.next (.next (.next .here)))
      (.next .here) .here (.cons a1 (.cons a0 e)) origin ?_ ?_ (u 0) (u 1)
    · exact coordinate_eval (.here : Slot [Vec 3,Vec 3] _) e 0
    · exact coordinate_eval (.next .here : Slot [R0,Vec 3,Vec 3] _) (.cons a0 e) 1

private theorem polarValue_eval (a : Fin 3 → Jet ℝ) :
    polarValue.eval (radialJetTensor a) =
      .cons (fun u => (a (u 0)).value) (.cons (fun u => (a 2).value * (a (u 0)).value) .nil) := by
  let e := radialJetTensor a
  let a2 := (coordinate (.here : Slot [Vec 3,Vec 3,Vec 3,Vec 3] _) 2).eval e
  have h : a2 = fun _ => (a 2).value := funext (coordinate_eval _ _ _)
  change (Tuple.cons (fun u => (a (u 0)).value) (.cons
    (fun u => ∑ k : Coord [], ∑ b : Coord [3],
     a2 k * (a (b 0)).value * (gate (u 0) (axis b) : ℝ)) .nil) :
      Tuple Tensor [Vec 3,Vec 3]) = _
  rw [h]
  simp only [sum_gate_vec, sum_scalar]
  rfl

private theorem firstProduct_eval (a d : Tensor (Vec 3)) :
    firstProduct.eval (.cons a (.cons d .nil)) = .cons d (.cons
      (fun u => d (vecCoord 2) * a u + a (vecCoord 2) * d u) .nil) := by
  let e : Tuple Tensor [Vec 3,Vec 3] := .cons a (.cons d .nil)
  let a2 := (coordinate (.here : Slot [Vec 3,Vec 3] _) 2).eval e
  let d2 := (coordinate (.next (.next .here) : Slot [R0,Vec 3,Vec 3] _) 2).eval (.cons a2 e)
  have ha : a2 = fun _ => a (vecCoord 2) := funext (coordinate_eval _ _ _)
  have hd : d2 = fun _ => d (vecCoord 2) := funext (coordinate_eval _ _ _)
  change (Tuple.cons d (.cons (fun u => ∑ k : Coord [], ∑ i : Coord [3], ∑ l : Coord [], ∑ j : Coord [3],
     (d2 l*a i+a2 k*d j) * (gate (u 0) (axis i) : ℝ) * (gate (u 0) (axis j) : ℝ)) .nil) :
        Tuple Tensor [Vec 3,Vec 3]) = _
  rw [ha,hd]
  have eta (u : Coord [3]) : vecCoord (u 0) = u := by
    funext j
    exact Fin.cases rfl (fun i => Fin.elim0 i) j
  simp only [sum_gate_vec, sum_scalar, eta]

private theorem polarFirst_eval (a : Fin 3 → Jet ℝ) (b : Bool) :
    let d := fun j => if b then (a j).firstV else (a j).firstW
    (polarFirst b).eval (radialJetTensor a) = .cons (fun u => d (u 0))
      (.cons (fun u => d 2 * (a (u 0)).value + (a 2).value * d (u 0)) .nil) := by
  cases b <;> simp only [polarFirst, TensorMap.pipeMaps_eval, Bool.false_eq_true, ↓reduceIte]
  · exact firstProduct_eval _ _
  · exact firstProduct_eval _ _

private theorem polarMixed_eval (a : Fin 3 → Jet ℝ) :
    polarMixed.eval (radialJetTensor a) =
      .cons (fun u => (a (u 0)).mixed) (.cons (fun u => ((a 2).mul (a (u 0))).mixed) .nil) := by
  let e := radialJetTensor a
  let A := (coordinate (.here : Slot [Vec 3,Vec 3,Vec 3,Vec 3] _) 2).eval e
  let V := (coordinate (.next (.next .here) : Slot [R0,Vec 3,Vec 3,Vec 3,Vec 3] _) 2).eval (.cons A e)
  let W := (coordinate (.next (.next (.next (.next .here))) : Slot [R0,R0,Vec 3,Vec 3,Vec 3,Vec 3] _) 2).eval
    (.cons V (.cons A e))
  let X := (coordinate (.next (.next (.next (.next (.next (.next .here))))) :
    Slot [R0,R0,R0,Vec 3,Vec 3,Vec 3,Vec 3] _) 2).eval (.cons W (.cons V (.cons A e)))
  have hA : A = fun _ => (a 2).value := funext (coordinate_eval _ _ _)
  have hV : V = fun _ => (a 2).firstV := funext (coordinate_eval _ _ _)
  have hW : W = fun _ => (a 2).firstW := funext (coordinate_eval _ _ _)
  have hX : X = fun _ => (a 2).mixed := funext (coordinate_eval _ _ _)
  change (Tuple.cons (fun u => (a (u 0)).mixed) (.cons
    (fun u => ∑ k : Coord [], ∑ i : Coord [3], ∑ l : Coord [], ∑ j : Coord [3],
      ∑ m : Coord [], ∑ b : Coord [3], ∑ n : Coord [], ∑ c : Coord [3],
      (X n*(a (i 0)).value + W m*(a (j 0)).firstV + V l*(a (b 0)).firstW + A k*(a (c 0)).mixed) *
      (gate (u 0) (axis i) : ℝ) * (gate (u 0) (axis j) : ℝ) *
        (gate (u 0) (axis b) : ℝ) * (gate (u 0) (axis c) : ℝ)) .nil) : Tuple Tensor [Vec 3,Vec 3]) = _
  rw [hA,hV,hW,hX]
  simp only [sum_gate_vec, sum_scalar, Jet.mul]
  congr 2
  funext u
  have z (j : Fin 3) : vecCoord j 0 = j := rfl
  simp only [z]
  ring

private theorem liftRadialFrame_eval (a : Fin 3 → Jet ℝ) :
    liftRadialFrame.eval (radialJetTensor a) = frameTensor (frameAt a) := by
  rw [liftRadialFrame]
  simp only [TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval, polarValue_eval, polarFirst_eval, polarMixed_eval,
    oneFrame_eval, Bool.false_eq_true, ↓reduceIte]
  have value (u : Coord [3,3]) :
      column (fun i => (a i).value) (fun i => (a 2).value * (a i).value) 1 (u 0) (u 1) =
        (frameAt a (u 0) (u 1)).value := by
    generalize u 0 = i
    generalize u 1 = j
    fin_cases i <;> fin_cases j <;> simp [column, frameAt, Jet.mul]
  have firstV (u : Coord [3,3]) :
      column (fun i => (a i).firstV) (fun i => (a 2).firstV * (a i).value + (a 2).value * (a i).firstV)
        0 (u 0) (u 1) = (frameAt a (u 0) (u 1)).firstV := by
    generalize u 0 = i
    generalize u 1 = j
    fin_cases i <;> fin_cases j <;> simp [column, frameAt, Jet.mul]
  have firstW (u : Coord [3,3]) :
      column (fun i => (a i).firstW) (fun i => (a 2).firstW * (a i).value + (a 2).value * (a i).firstW)
        0 (u 0) (u 1) = (frameAt a (u 0) (u 1)).firstW := by
    generalize u 0 = i
    generalize u 1 = j
    fin_cases i <;> fin_cases j <;> simp [column, frameAt, Jet.mul]
  have mixed (u : Coord [3,3]) :
      column (fun i => (a i).mixed) (fun i => ((a 2).mul (a i)).mixed) 0 (u 0) (u 1) =
        (frameAt a (u 0) (u 1)).mixed := by
    generalize u 0 = i
    generalize u 1 = j
    fin_cases i <;> fin_cases j <;> simp [column, frameAt, Jet.mul]
  have vecZero (j : Fin 3) : vecCoord j 0 = j := rfl
  simp only [frameTensor, Tuple.append, vecZero, value, firstV, firstW, mixed]

theorem frameJetMap_eval (y v w : Space) (hy : y ≠ 0) :
    frameJetMap.eval (frameInputs y v w) =
      frameTensor (fun i j => Jet.atPoint (fun z => frame z i j) y v w) := by
  rw [frameJetMap, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval, reciprocal_eval]
  change liftRadialFrame.eval (radialVectorJet.eval
    ((frameInputs y v w).append (scalarJetTensor (reciprocalAt y v w)))) = _
  simp only [radialVector_eval, liftRadialFrame_eval, frameAt_eq y v w hy]

end
end AlpogeBuckmaster.Translation.VelocityChart
