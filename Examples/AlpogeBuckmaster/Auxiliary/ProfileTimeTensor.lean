import Certificate.ProfileTime
import Auxiliary.ProfileTimePhase
import Auxiliary.AffineEvaluation

namespace AlpogeBuckmaster.Translation.ProfileTime
open NumericalCertificates RealNode ProfileField Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open private localValue one sumFrom from Certificate.ProfileField
open private gate sum_one singleton_repr vecCoord_eta axisOrbit_eval nonaxisOrbit_eval one_eval
  from Translation.OrbitEvaluationTensor
open private addVectors from Certificate.ProfileTime
open private eval_add eval_mul_add from Auxiliary.AffineEvaluation
noncomputable section

def input (w : Tensor (Vec n)) (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) :
    Tuple Tensor (Query c n) :=
  .cons w (.cons q (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil)))

def atPoint (m : TensorMap (Query c n) [Vec 3]) (w : Tensor (Vec n)) (q : Tensor (Vec c.parameters))
    (σ : ℝ) (y : Space) (i : Fin 3) : ℝ :=
  (m.eval (input w q σ y)).get .here (vecCoord i)

private theorem input_member (c : Chart) (r : Member) (w : Tensor (r.localData c))
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) :
    input (c:=c) w q σ y = memberInputs c r w q σ y := rfl

private theorem moveTime_eval (c : Chart) (m : ℤ) (w : Tensor (Vec n)) (q : Tensor (Vec c.parameters))
    (σ : ℝ) (y : Space) :
    (moveTime c n m).eval (input w q σ y) = input w q (σ + phaseShift m) y := by
  unfold moveTime input
  conv_lhs => whnf
  simp only [Tuple.get, selectTensors]
  congr 3
  funext u
  change (∑ v : Coord [], _) = σ + phaseShift m
  calc
    _ = ∑ _ : Coord [], (σ + phaseShift m) := by
      apply Finset.sum_congr rfl
      intro v _
      change σ + (((1 : ℤ) : ℝ) / (((4 : ℤ) : ℝ)*(m : ℝ))) = σ + phaseShift m
      simp [phaseShift]
    _ = _ := by simp [Coord]

private theorem multiplyFrequency_eval (m : ℤ) (v : Tuple Tensor [Vec 3]) (i : Fin 3) :
    ((multiplyFrequency m).eval v).get .here (vecCoord i) = frequency m * v.get .here (vecCoord i) := by
  rw [singleton_repr v]
  let f := v.get .here
  change (∑ u : Coord [3], ((((2 : ℤ) : ℝ) * Real.pi * (m : ℝ)) * f u) * gate i (u 0)) =
    frequency m * f (vecCoord i)
  simpa only [vecCoord_eta, frequency, Int.cast_ofNat] using sum_one i (fun j => frequency m * f (vecCoord j))

theorem member_eval (c : Chart) (r : Member) (w : Tensor (r.localData c)) (q : Tensor (Vec c.parameters))
    (σ : ℝ) (y : Space) (i : Fin 3) :
    atPoint (member c r) w q σ y i =
      frequency (harmonic r) * atPoint (localValue c r) w q (σ + phaseShift (harmonic r)) y i := by
  unfold atPoint member
  rw [TensorMap.pipeMaps_eval, TensorMap.pipeMaps_eval, moveTime_eval, multiplyFrequency_eval]

private theorem harmonic_eq (r : Member) : harmonic r = labelTime r.paperKey.label := by
  cases r <;> rfl

set_option maxHeartbeats 650000 in
theorem member_hasDerivAt (c : Chart) (r : Member) (w : Tensor (r.localData c)) (q : Tensor (Vec c.parameters))
    (P : ShapeParams) (A : KeyAmp) (σ : ℝ) (y : Space) (i : Fin 3)
    (rep : ∀ s x, ((representativeValue c r).eval (memberInputs c r w q s x)).get .here (vecCoord i) =
        keyVector P r.paperKey A s x i) :
    HasDerivAt (fun s => atPoint (localValue c r) w q s y i) (atPoint (member c r) w q σ y i) σ := by
  rw [member_eval, harmonic_eq]
  let V (x : Space) (s : ℝ) := (keyVector P r.paperKey A s x i).re
  let m := labelTime r.paperKey.label
  have slope (x : Space) : HasDerivAt (V x) (frequency m * V x (σ+phaseShift m)) σ :=
    keyVector_re_hasDerivAt P r.paperKey A σ x i
  cases r with
  | nonaxis g k hm hr hp =>
    let r := Member.nonaxis g k hm hr hp
    let R (s : ℝ) (x : Space) :=
      ((representativeValue c r).eval (memberInputs c r w q s x)).get .here (vecCoord i)
    have hR (s : ℝ) (x : Space) : (R s x).re = V x s := congrArg Complex.re (rep s x)
    have point (s : ℝ) : atPoint (localValue c r) w q s y i =
        if 2*k.timeLabel = k.azimuth ∧ k.phaseIndex = 0 then 2*V y s
        else 2*(V y s+frameSign i*V (flipPoint y) s) := by
      have h : atPoint (localValue c r) w q s y i =
          if 2*k.timeLabel = k.azimuth ∧ k.phaseIndex = 0 then 2*(R s y).re
          else 2*((R s y).re+frameSign i*(R s (flipPoint y)).re) :=
        nonaxisOrbit_eval (layout c g) k hm hr hp w q s y i
      simpa only [hR] using h
    change HasDerivAt (fun s => atPoint (localValue c r) w q s y i)
      (frequency m * atPoint (localValue c r) w q (σ+phaseShift m) y i) σ
    by_cases h : 2*k.timeLabel = k.azimuth ∧ k.phaseIndex = 0
    · simp only [point, ite_eq_left h]
      convert (slope y).const_mul 2 using 1
      ring
    · simp only [point, ite_eq_right h]
      convert ((slope y).add ((slope (flipPoint y)).const_mul (frameSign i))).const_mul 2 using 1
      ring
  | axis g h l k ht hx =>
    let r := Member.axis g h l k ht hx
    let R (s : ℝ) := ((representativeValue c r).eval (memberInputs c r w q s y)).get .here (vecCoord i)
    have hR (s : ℝ) : (R s).re = V y s := congrArg Complex.re (rep s y)
    have point (s : ℝ) : atPoint (localValue c r) w q s y i =
        if l=0 ∧ k=0 then V y s else 2*V y s := by
      have eq : atPoint (localValue c r) w q s y i =
          if l=0 ∧ k=0 then (R s).re else 2*(R s).re :=
        axisOrbit_eval (layout c g) c.originDegree h l k c.wholeOrigin ht hx (memberInputs c r w q s y) i
      simpa only [hR] using eq
    change HasDerivAt (fun s => atPoint (localValue c r) w q s y i)
      (frequency m * atPoint (localValue c r) w q (σ+phaseShift m) y i) σ
    by_cases fixed : l=0 ∧ k=0
    · simpa only [point, ite_eq_left fixed] using! slope y
    · simp only [point, ite_eq_right fixed]
      convert (slope y).const_mul 2 using 1
      ring

private theorem memberAt_eval (c : Chart) (r : Member) (off : ℕ) (w : Tensor (Vec n))
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) (i : Fin 3) :
    atPoint (memberAt c n off r) w q σ y i = atPoint (member c r)
      ((gather c r off (.here : Slot [Vec n] _)).eval (.cons w .nil)) q σ y i := by
  unfold atPoint memberAt
  rw [TensorMap.pipeMaps_eval]
  rfl

private theorem old_cons (c : Chart) (r : Member) (rs : List Member) (off : ℕ) (w : Tensor (Vec n))
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) (i : Fin 3) :
    atPoint (sumFrom c n off (r::rs)) w q σ y i =
      atPoint (localValue c r) ((gather c r off (.here : Slot [Vec n] _)).eval (.cons w .nil)) q σ y i +
      atPoint (sumFrom c n (off+r.width) rs) w q σ y i := by
  unfold atPoint
  rw [sumFrom, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  refine (eval_add ((one c r off).eval (input w q σ y))
    ((sumFrom c n (off+r.width) rs).eval (input w q σ y)) i).trans ?_
  exact congrArg (fun a => a + _) (one_eval c r off w q σ y i)

private theorem derivative_cons (c : Chart) (r : Member) (rs : List Member) (off : ℕ)
    (w : Tensor (Vec n)) (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) (i : Fin 3) :
    atPoint (sumTime c n off (r::rs)) w q σ y i =
      atPoint (member c r) ((gather c r off (.here : Slot [Vec n] _)).eval (.cons w .nil)) q σ y i +
      atPoint (sumTime c n (off+r.width) rs) w q σ y i := by
  unfold atPoint
  rw [sumTime,TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval]
  unfold addVectors
  refine (eval_add ((memberAt c n off r).eval (input w q σ y))
    ((sumTime c n (off+r.width) rs).eval (input w q σ y)) i).trans ?_
  exact congrArg (fun a => a + _) (memberAt_eval c r off w q σ y i)

theorem sum_hasDerivAt (c : Chart) (rs : List Member) (off : ℕ) (w : Tensor (Vec n))
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) (i : Fin 3)
    (localSlope : ∀ (pre : List Member) (r : Member) (post : List Member), rs = pre++r::post →
      let v := (gather c r (off+(pre.map Member.width).sum) (.here : Slot [Vec n] _)).eval (.cons w .nil)
      HasDerivAt (fun s => atPoint (localValue c r) v q s y i) (atPoint (member c r) v q σ y i) σ) :
    HasDerivAt (fun s => atPoint (sumFrom c n off rs) w q s y i)
      (atPoint (sumTime c n off rs) w q σ y i) σ := by
  induction rs generalizing off with
  | nil => exact hasDerivAt_const σ (0 : ℝ)
  | cons r rs ih =>
    simp_rw [old_cons, derivative_cons]
    have first := localSlope [] r rs rfl
    have rest := ih (off+r.width) (fun pre a post h => by
      simpa only [List.map_cons, List.sum_cons, Nat.add_assoc] using
        localSlope (r::pre) a post (by rw [h,List.cons_append]))
    simpa only [List.map_nil, List.sum_nil, Nat.add_zero, Pi.add_apply] using! first.add rest

end
end AlpogeBuckmaster.Translation.ProfileTime
