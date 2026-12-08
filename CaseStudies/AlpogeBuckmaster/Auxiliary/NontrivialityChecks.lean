import Certificate.Nontriviality
import Auxiliary.ShiftFields
import Claims
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.Nontriviality

open NumericalCertificates RealNode ShiftEnclosure Breakdown
open private withInputs inputRefs liftRefs withBound withVars scalarSlot from NumericalCertificates.DSL
open private sumPositions lookup from NumericalCertificates.Real
noncomputable section

local macro "reduce_scalar_map" : tactic =>
  `(tactic| (
    simp only [withInputs, inputRefs, liftRefs, withBound, withVars, scalarSlot,
      TensorMap.eval, selectTensors, Tuple.get]
    dsimp only [Step.eval, sumPositions, selectTensors, Expr.eval, lookup, Tuple.get,
      HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, HMul.hMul, Mul.mul, HDiv.hDiv, Div.div,
      HPow.hPow, OfNat.ofNat, Expr.magnitude]))

abbrev r0 (x : ℝ) : Tensor R0 := fun _ => x

abbrev scalarIndex : Coord [] := fun i => Fin.elim0 i

theorem scalarIndex_eq (u : Coord []) : u = scalarIndex := by
  funext i
  exact Fin.elim0 i

def args (s : Layout) (b : Tensor Bounds) (w : Tensor (Data s))
    (ε : ℝ) (z : Tensor (Vec s.chart.parameters)) (σ : ℝ) (y h : Space) : Tuple Tensor (Inputs s) :=
  .cons b (.cons w (.cons (r0 ε) (.cons z (.cons (r0 σ) (.cons (vectorTensor y) (.cons (vectorTensor h) .nil))))))

/-- The finite outputs are scalars, so each has one coordinate. -/
def Positive : {n : ℕ} → Tuple Tensor (List.replicate n R0) → Prop
  | 0, _ => True
  | _ + 1, .cons a rest => 0 < a scalarIndex ∧ Positive rest

def Passes (s : Layout) (b : Tensor Bounds) (w : Tensor (Data s)) : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ (z : Tensor (Vec s.chart.parameters)) (σ : ℝ) (y h : Space),
    let t := args s b w ε z σ y h
    Positive (n := 7) ((budgets s).eval t) ∧ Positive (n := 1) ((upper s).eval t) ∧
      (Positive (n := 3) ((lowerDomain s).eval t) → Positive (n := 1) ((lower s).eval t))

abbrev entry (b : Tensor Bounds) (i : ℕ) : ℝ := packedEntry b 0 i

def centre (b : Tensor Bounds) : Space :=
  WithLp.toLp 2 (fun i : Fin 3 => entry b i.val)

abbrev project (s : Layout) (w : Tensor (Data s)) (z : Tensor (Vec s.chart.parameters)) :
    Tensor (Vec s.chart.parameters) := ((projectSeed s).eval (.cons w (.cons z .nil))).get .here

private theorem coord_eta {n : ℕ} (u : Coord [n]) : vecCoord (u 0) = u := by
  funext j
  exact Fin.cases rfl (fun i => Fin.elim0 i) j

private theorem basis_zero (x : Space) (i : Fin 3) :
    (x 0 • unitVector 0) i = (if i = 0 then x 0 else 0) := by
  by_cases hi : i = 0 <;> simp [unitVector, hi]

private theorem directional_eval (s : Layout) (b : Tensor Bounds) (w : Tensor (Data s))
    (ε σ : ℝ) (z : Tensor (Vec s.chart.parameters)) (y h : Space) :
    (directionalArgs s).eval (args s b w ε z σ y h) =
      (baseArgs s).eval (args s b w ε z σ y (h 0 • unitVector 0)) := by
  let t := args s b w ε z σ y h
  let seed : Slot (Inputs s) (Vec 3) := .next (.next (.next (.next (.next (.next .here)))))
  let first := (readAt seed 0).eval t
  have hv (p : Coord []) : first p = h 0 := by
    rw [show first p = _ from readAt_eval seed 0 t p]
    rfl
  change Tuple.cons w (.cons (r0 ε) (.cons z (.cons (r0 σ) (.cons (vectorTensor y)
    (.cons (F := Tensor) (a := Vec 3) (fun u : Coord [3] => ∑ p : Coord [],
      (((if ((u 0).val : ℤ) - 0 = 0 then 1 else 0) : ℤ) : ℝ) * first p) .nil))))) = _
  have axisEq : (fun u : Coord [3] => ∑ p : Coord [],
      (((if ((u 0).val : ℤ) - 0 = 0 then 1 else 0) : ℤ) : ℝ) * first p) =
      vectorTensor (h 0 • unitVector 0) := by
    funext u
    simp only [hv, vectorTensor, basis_zero, sub_zero]
    let i : Fin 3 := u 0
    have hzero : (((i.val : ℤ) = 0) ↔ i = 0) := by
      constructor
      · intro hz
        apply Fin.ext
        change i.val = 0
        exact Int.ofNat_inj.mp hz
      · intro hz
        rw [hz]
        rfl
    change (∑ _ : Coord [], (((if (i.val : ℤ) = 0 then 1 else 0) : ℤ) : ℝ) * h 0) =
      if i = 0 then h 0 else 0
    by_cases h0 : i = 0
    · rw [ite_eq_left (hzero.2 h0), ite_eq_left h0]
      simp [Coord]
    · rw [ite_eq_right (fun hz => h0 (hzero.1 hz)), ite_eq_right h0]
      simp [Coord]
  rw [axisEq]
  rfl

abbrev sample (s : Layout) (w : Tensor (Data s)) (q : Fin s.chart.parameters → ℝ)
    (σ : ℝ) (y : Space) : Tensor (Vec 3) :=
  ((familyField s).eval (.cons w (.cons (fun u => q (u 0)) (.cons (r0 σ) (.cons (vectorTensor y) .nil))))).get .here

private theorem sample_coord (s : Layout) (w : Tensor (Data s)) (q : Fin s.chart.parameters → ℝ)
    (σ : ℝ) (y : Space) (u : Coord [3]) :
    sample s w q σ y u = familyAt s w q σ y (u 0) := by
  rw [← coord_eta u]
  rfl

private theorem singleton_repr (v : Tuple Tensor [t]) : v = .cons (v.get .here) .nil := by
  cases v with | cons a t => cases t; rfl

private theorem lengths_eval (a b : Tensor (Vec 3)) (x y z : Space) (len : ℝ)
    (ha : ∀ u, a u = x (u 0)) (hb : ∀ u, b u = y (u 0)) :
    secantLengths.eval (.cons a (.cons b (.cons (vectorTensor z) (.cons (r0 len) .nil)))) =
      .cons (r0 ‖y-x‖) (.cons (r0 ‖z‖) (.cons (r0 len) .nil)) := by
  let e : Tuple Tensor [Vec 3,Vec 3,Vec 3,R0] :=
    .cons a (.cons b (.cons (vectorTensor z) (.cons (r0 len) .nil)))
  let d := (distance (.here : Slot [Vec 3,Vec 3,Vec 3,R0] _) (.next .here)).eval e
  let r := (normSq ((.next (.next (.next .here))) : Slot (R0 :: [Vec 3,Vec 3,Vec 3,R0]) _)).eval (.cons d e)
  have hd (u : Coord []) : d u = ‖y-x‖ ^ 2 := distance_eval (.here : Slot [Vec 3,Vec 3,Vec 3,R0] _) (.next .here) e x y ha hb u
  have hr (u : Coord []) : r u = ‖z‖ ^ 2 :=
    normSq_eval ((.next (.next (.next .here))) : Slot (R0 :: [Vec 3,Vec 3,Vec 3,R0]) _) (.cons d e) z (fun _ => rfl) u
  change Tuple.cons (F := Tensor) (a := R0) (fun _ => ∑ u : Coord [], Real.sqrt (d u))
    (.cons (a := R0) (fun _ => ∑ u : Coord [], Real.sqrt (r u)) (.cons (r0 len) .nil)) = _
  simp [hd, hr, Real.sqrt_sq (norm_nonneg _), Coord]
  exact ⟨rfl, rfl⟩

attribute [local irreducible] familyField familyAt projectSeed positions

theorem secants_eval (s : Layout) (b : Tensor Bounds) (w : Tensor (Data s))
    (ε σ : ℝ) (z : Tensor (Vec s.chart.parameters)) (y h : Space) (q : Fin s.chart.parameters → ℝ)
    (hq : project s w z = fun u => q (u 0)) :
    (secants s).eval ((baseArgs s).eval (args s b w ε z σ y h)) =
      let h' := displacement (packedEntry w 0 (offStep s)) h
      .cons (r0 ‖familyAt s w q σ (y+h')-familyAt s w q σ y‖)
        (.cons (r0 ‖y‖) (.cons (r0 ‖h'‖) .nil)) := by
  let t := ((baseArgs s).eval (args s b w ε z σ y h))
  let h' := displacement (packedEntry w 0 (offStep s)) h
  let p : Tuple Tensor [Vec s.chart.parameters,Data s,R0,Vec 3,Vec 3,R0] :=
    .cons (fun u => q (u 0)) (.cons w (.cons (r0 σ) (.cons (vectorTensor y)
      (.cons (vectorTensor (y+h')) (.cons (r0 ‖h'‖) .nil)))))
  have dom : (domain s).eval t = .cons (fun u => q (u 0)) .nil := by
    rw [singleton_repr ((domain s).eval t)]
    rw [← hq, domain, pipeMaps, TensorMap.pipeMaps_eval]
    rfl
  have samp : (sampleArgs s).eval t = p := by
    simp only [sampleArgs, TensorMap.pairMaps_eval, dom]
    rw [show (positions s).eval t = _ from positions_eval s w (r0 ε) (r0 σ) z y h]
    rfl
  change (secants s).eval t = _
  simp only [secants, fieldSamples, TensorMap.pipeMaps_eval, samp, TensorMap.pairMaps_eval]
  have left : (familyField s).eval ((sampleLeft s).eval p) = .cons (sample s w q σ y) .nil :=
    singleton_repr _
  have right : (familyField s).eval ((sampleRight s).eval p) = .cons (sample s w q σ (y+h')) .nil :=
    singleton_repr _
  rw [left, right]
  exact lengths_eval _ _ _ _ y ‖h'‖ (sample_coord s w q σ y) (sample_coord s w q σ (y+h'))

set_option maxHeartbeats 500000 in
theorem lowerDomain_eval (s : Layout) (b : Tensor Bounds) (w : Tensor (Data s))
    (ε σ : ℝ) (z : Tensor (Vec s.chart.parameters)) (y h : Space) :
    Positive (n := 3) ((lowerDomain s).eval (args s b w ε z σ y h)) ↔
      0 < entry b 3 ^ 2 - ‖y-centre b‖^2 ∧
      0 < σ - entry b 4 ∧ 0 < entry b 5 - σ := by
  let t : Tuple Tensor [Bounds,R0,Vec 3] := .cons b (.cons (r0 σ) (.cons (vectorTensor y) .nil))
  rw [lowerDomain, TensorMap.pipeMaps_eval]
  change Positive (n := 3) (lowerDomainResidual.eval t) ↔ _
  let c : Tensor (Vec 3) := (slice (.here : Slot [Bounds,R0,Vec 3] _) 0).eval t
  let r := (readAt (.next .here : Slot [Vec 3,Bounds,R0,Vec 3] _) 3).eval (.cons c t)
  let a := (readAt (.next (.next .here) : Slot [R0,Vec 3,Bounds,R0,Vec 3] _) 4).eval
    (.cons r (.cons c t))
  let b' := (readAt (.next (.next (.next .here)) : Slot [R0,R0,Vec 3,Bounds,R0,Vec 3] _) 5).eval
    (.cons a (.cons r (.cons c t)))
  let dEnv : Tuple Tensor [R0,R0,R0,Vec 3,Bounds,R0,Vec 3] := .cons b' (.cons a (.cons r (.cons c t)))
  let d := (distance (.next (.next (.next .here)) : Slot [R0,R0,R0,Vec 3,Bounds,R0,Vec 3] (Vec 3))
    (.next (.next (.next (.next (.next (.next .here))))))).eval dEnv
  have hc (u : Coord [3]) : c u = (centre b) (u 0) := by
    rw [← coord_eta u]
    exact slice_packedEntry (.here : Slot [Bounds,R0,Vec 3] _) t 0 (by decide) (u 0)
  have hd (j : Coord []) : d j = ‖y-centre b‖^2 :=
    distance_eval (.next (.next (.next .here)) : Slot [R0,R0,R0,Vec 3,Bounds,R0,Vec 3] (Vec 3))
      (.next (.next (.next (.next (.next (.next .here)))))) dEnv (centre b) y hc (fun _ => rfl) j
  have hr (j : Coord []) : r j = entry b 3 := readAt_eval _ _ _ j
  have ha (j : Coord []) : a j = entry b 4 := readAt_eval _ _ _ j
  have hb (j : Coord []) : b' j = entry b 5 := readAt_eval _ _ _ j
  change
    (0 < (Finset.univ.sum fun (i : Coord []) => Finset.univ.sum fun (j : Coord []) => r i ^ 2 - d j) ∧
      0 < (Finset.univ.sum fun (_ : Coord []) => Finset.univ.sum fun (j : Coord []) => σ - a j) ∧
      0 < (Finset.univ.sum fun (j : Coord []) => Finset.univ.sum fun (_ : Coord []) => b' j - σ) ∧ True) ↔ _
  simp [hr,ha,hb,hd,Coord]


theorem budgets_eval (s : Layout) (b : Tensor Bounds) (w : Tensor (Data s))
    (ε σ : ℝ) (z : Tensor (Vec s.chart.parameters)) (y h : Space) :
    Positive (n := 7) ((budgets s).eval (args s b w ε z σ y h)) ↔
      0 < entry b 3 ∧ 0 < entry b 4 + ε ∧ 0 < 1 - entry b 5 + ε ∧
      0 < entry b 5 - entry b 4 ∧ 0 < entry b 6 ∧ 0 < entry b 7 ∧
      4 * packedEntry w 0 ScalarField.sizeBound.column ^ 2 /
        packedEntry w 0 ScalarField.weight.column <
        4 * Real.pi * entry b 3 ^ 3 * (entry b 5 - entry b 4) * entry b 6 ^ 2 / 3 := by
  let t := args s b w ε z σ y h
  let R := (readAt (.here : Slot (Inputs s) _) 3).eval t
  let A := (readAt (.next .here : Slot (R0 :: Inputs s) _) 4).eval (.cons R t)
  let B := (readAt ((.next (.next .here)) : Slot (R0 :: R0 :: Inputs s) _) 5).eval (.cons A (.cons R t))
  let L := (readAt ((.next (.next (.next .here))) : Slot (R0 :: R0 :: R0 :: Inputs s) _) 6).eval
    (.cons B (.cons A (.cons R t)))
  let U := (readAt ((.next (.next (.next (.next .here)))) : Slot (R0 :: R0 :: R0 :: R0 :: Inputs s) _) 7).eval
    (.cons L (.cons B (.cons A (.cons R t))))
  let S := (readAt ((.next (.next (.next (.next (.next (.next .here)))))) : Slot (R0 :: R0 :: R0 :: R0 :: R0 :: Inputs s) _)
    ScalarField.sizeBound.column).eval (.cons U (.cons L (.cons B (.cons A (.cons R t)))))
  let W := (readAt ((.next (.next (.next (.next (.next (.next (.next .here))))))) : Slot (R0 :: R0 :: R0 :: R0 :: R0 :: R0 :: Inputs s) _)
    ScalarField.weight.column).eval (.cons S (.cons U (.cons L (.cons B (.cons A (.cons R t))))))
  have hr : R = r0 (entry b 3) := funext (readAt_eval _ _ _)
  have ha : A = r0 (entry b 4) := funext (readAt_eval _ _ _)
  have hb : B = r0 (entry b 5) := funext (readAt_eval _ _ _)
  have hl : L = r0 (entry b 6) := funext (readAt_eval _ _ _)
  have hu : U = r0 (entry b 7) := funext (readAt_eval _ _ _)
  have hs : S = r0 (packedEntry w 0 ScalarField.sizeBound.column) := funext (readAt_eval _ _ _)
  have hw : W = r0 (packedEntry w 0 ScalarField.weight.column) := funext (readAt_eval _ _ _)
  rw [budgets, TensorMap.pipeMaps_eval]
  change Positive (n := 7)
      (budgetResidual.eval (.cons R (.cons A (.cons B (.cons L (.cons U (.cons S (.cons W (.cons (r0 ε) .nil))))))))) ↔ _
  rw [hr, ha, hb, hl, hu, hs, hw]
  have formula (r a b l u size weight : ℝ) :
      Positive (n := 7) (budgetResidual.eval (.cons (r0 r) (.cons (r0 a) (.cons (r0 b) (.cons (r0 l)
        (.cons (r0 u) (.cons (r0 size) (.cons (r0 weight) (.cons (r0 ε) .nil))))))))) ↔
        0 < r ∧ 0 < a+ε ∧ 0 < 1-b+ε ∧ 0 < b-a ∧ 0 < l ∧ 0 < u ∧
          4*size^2/weight < 4*Real.pi*r^3*(b-a)*l^2/3 := by
    unfold budgetResidual
    reduce_scalar_map
    simp [Coord, Tuple.get, r0]
    change (0 < r ∧ 0 < a+ε ∧ 0 < 1-b+ε ∧ 0 < b-a ∧ 0 < l ∧ 0 < u ∧
      0 < 4*Real.pi*r^3*(b-a)*l^2/3 - 4*size^2/weight ∧ True) ↔
      0 < r ∧ 0 < a+ε ∧ 0 < 1-b+ε ∧ 0 < b-a ∧ 0 < l ∧ 0 < u ∧
        4*size^2/weight < 4*Real.pi*r^3*(b-a)*l^2/3
    simp only [and_true, sub_pos]
  exact formula ..

private theorem upperResidual_eval (difference radius len budget ε : ℝ) :
    Positive (n := 1) (upperResidual.eval
      (.cons (r0 difference) (.cons (r0 radius) (.cons (r0 len) (.cons (r0 budget) (.cons (r0 ε) .nil)))))) ↔
      0 < budget / (1+radius^2) * len - difference + ε := by
  unfold upperResidual
  reduce_scalar_map
  simp [Coord, Tuple.get, r0]
  change (0 < budget * len / (1+radius^2) - difference + ε ∧ True) ↔
    0 < budget / (1+radius^2) * len - difference + ε
  rw [div_mul_eq_mul_div, and_true]

set_option maxHeartbeats 800000 in
theorem upper_eval (s : Layout) (b : Tensor Bounds) (w : Tensor (Data s))
    (ε σ : ℝ) (z : Tensor (Vec s.chart.parameters)) (y h : Space) (q : Fin s.chart.parameters → ℝ)
    (hq : project s w z = fun u => q (u 0)) :
    let h' := displacement (packedEntry w 0 (offStep s)) h
    Positive (n := 1) ((upper s).eval (args s b w ε z σ y h)) ↔
      0 < entry b 7 / (1+‖y‖^2) * ‖h'‖ -
        ‖familyAt s w q σ (y+h')-familyAt s w q σ y‖ + ε := by
  intro h'
  let t := args s b w ε z σ y h
  let U := (readAt (.here : Slot (Inputs s) _) 7).eval t
  have hu : U = r0 (entry b 7) := funext (readAt_eval _ _ _)
  rw [upper, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval,
    secants_eval s b w ε σ z y h q hq]
  change Positive (n := 1) (upperResidual.eval (.cons (r0 ‖familyAt s w q σ (y+h')-familyAt s w q σ y‖)
    (.cons (r0 ‖y‖) (.cons (r0 ‖h'‖) (.cons U (.cons (r0 ε) .nil)))))) ↔ _
  rw [hu]
  exact upperResidual_eval ..

set_option maxHeartbeats 800000 in
theorem lower_value (s : Layout) (b : Tensor Bounds) (w : Tensor (Data s))
    (ε σ : ℝ) (z : Tensor (Vec s.chart.parameters)) (y h : Space) (q : Fin s.chart.parameters → ℝ)
    (hq : project s w z = fun u => q (u 0)) :
    let h' := displacement (packedEntry w 0 (offStep s)) (h 0 • unitVector 0)
    ((lower s).eval (args s b w ε z σ y h)).get .here scalarIndex =
      ‖familyAt s w q σ (y+h')-familyAt s w q σ y‖ - entry b 6 * ‖h'‖ + ε := by
  intro h'
  let L := (readAt (.here : Slot (Inputs s) _) 6).eval (args s b w ε z σ y h)
  have hl : L = r0 (entry b 6) := funext (readAt_eval _ _ _)
  rw [lower, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval,
    directional_eval s b w ε σ z y h, secants_eval s b w ε σ z y (h 0 • unitVector 0) q hq]
  change (lowerResidual.eval (.cons (r0 ‖familyAt s w q σ (y+h')-familyAt s w q σ y‖)
    (.cons (r0 ‖y‖) (.cons (r0 ‖h'‖) (.cons L (.cons (r0 ε) .nil)))))).get .here scalarIndex = _
  rw [hl]
  unfold lowerResidual
  reduce_scalar_map
  simp [Coord, Tuple.get, r0]

theorem positive_one (out : Tuple Tensor [R0]) :
    Positive (n := 1) out ↔ 0 < out.get .here scalarIndex := by
  cases out with | cons a t =>
  cases t
  exact ⟨And.left, fun h => ⟨h, trivial⟩⟩

theorem lower_eval (s : Layout) (b : Tensor Bounds) (w : Tensor (Data s))
    (ε σ : ℝ) (z : Tensor (Vec s.chart.parameters)) (y h : Space) (q : Fin s.chart.parameters → ℝ)
    (hq : project s w z = fun u => q (u 0)) :
    let h' := displacement (packedEntry w 0 (offStep s)) (h 0 • unitVector 0)
    Positive (n := 1) ((lower s).eval (args s b w ε z σ y h)) ↔
      0 < ‖familyAt s w q σ (y+h')-familyAt s w q σ y‖ - entry b 6 * ‖h'‖ + ε := by
  rw [positive_one, lower_value s b w ε σ z y h q hq]


end
end AlpogeBuckmaster.Translation.Nontriviality
