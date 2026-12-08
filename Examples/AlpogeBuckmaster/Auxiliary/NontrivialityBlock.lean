import Auxiliary.NontrivialityChecks

namespace AlpogeBuckmaster.Translation.Nontriviality
open NumericalCertificates RealNode ShiftEnclosure Breakdown
open private withInputs inputRefs liftRefs withBound withVars scalarSlot from NumericalCertificates.DSL
open private sumPositions lookup from NumericalCertificates.Real
noncomputable section

attribute [local irreducible] upper lower lowerDomain budgets

private theorem scalar_eq (a : Tensor R0) : a = r0 (a scalarIndex) :=
  funext fun u => congrArg a (scalarIndex_eq u)

private theorem positivePart_eval (v : ℝ) : (v + √(v ^ 2)) / 2 = max 0 v := by
  rw [Real.sqrt_sq_eq_abs]
  rcases le_total 0 v with h | h
  · rw [max_eq_right h, abs_of_nonneg h]
    ring
  · rw [max_eq_left h, abs_of_nonpos h]
    ring

private theorem positivePartStep_eval (a : Slot Γ R0) (e : Tuple Tensor Γ) (v : ℝ)
    (ha : e.get a = r0 v) : (positivePart a).eval e = r0 (max 0 v) := by
  funext o
  change (∑ i : Coord [], (e.get a i + √(e.get a i ^ 2))/((2:ℤ):ℝ)) = _
  rw [ha]
  simp [Coord]
  exact positivePart_eval v

attribute [local irreducible] positivePart

private theorem gateProduct_eval (a b c m e : ℝ) :
    (gateProduct.eval (.cons (r0 a) (.cons (r0 b) (.cons (r0 c)
      (.cons (r0 m) (.cons (r0 e) .nil)))))).get .here scalarIndex = a * b * c * m + e := by
  unfold gateProduct
  simp only [withInputs, inputRefs, liftRefs, withBound, withVars, scalarSlot,
    TensorMap.eval, selectTensors, Tuple.get]
  dsimp only [Step.eval, sumPositions, selectTensors, Expr.eval, lookup, Tuple.get,
    HAdd.hAdd, Add.add, HMul.hMul, Mul.mul]
  simp [Coord, Tuple.get, r0]

set_option maxHeartbeats 400000 in
private theorem gate_eval_constants (a b c m e : ℝ) :
    Positive (n := 1) (gatedResidual.eval (.cons (r0 a) (.cons (r0 b) (.cons (r0 c)
      (.cons (r0 m) (.cons (r0 e) .nil)))))) ↔
    0 < max 0 a * max 0 b * max 0 c * m + e := by
  let t : Tuple Tensor [R0,R0,R0,R0,R0] :=
    .cons (r0 a) (.cons (r0 b) (.cons (r0 c) (.cons (r0 m) (.cons (r0 e) .nil))))
  let A := (positivePart (.here : Slot [R0,R0,R0,R0,R0] _)).eval t
  let B := (positivePart (.next (.next .here) : Slot [R0,R0,R0,R0,R0,R0] _)).eval (.cons A t)
  let C := (positivePart (.next (.next (.next (.next .here))) : Slot [R0,R0,R0,R0,R0,R0,R0] _)).eval
    (.cons B (.cons A t))
  have ha : A = r0 (max 0 a) := positivePartStep_eval _ _ a rfl
  have hb : B = r0 (max 0 b) := positivePartStep_eval _ _ b rfl
  have hc : C = r0 (max 0 c) := positivePartStep_eval _ _ c rfl
  have factors : gateFactors.eval t =
      .cons (r0 (max 0 a)) (.cons (r0 (max 0 b)) (.cons (r0 (max 0 c)) (.cons (r0 m) (.cons (r0 e) .nil)))) := by
    change Tuple.cons A (.cons B (.cons C (.cons (r0 m) (.cons (r0 e) .nil)))) = _
    rw [ha, hb, hc]
  change Positive (n := 1) (gatedResidual.eval t) ↔ _
  rw [positive_one, gatedResidual, TensorMap.pipeMaps_eval, factors, gateProduct_eval]


private theorem gate_eval (a b c m e : Tensor R0) :
    Positive (n := 1) (gatedResidual.eval (.cons a (.cons b (.cons c (.cons m (.cons e .nil)))))) ↔
    0 < max 0 (a scalarIndex) * max 0 (b scalarIndex) * max 0 (c scalarIndex) * m scalarIndex + e scalarIndex := by
  conv_lhs => rw [scalar_eq a, scalar_eq b, scalar_eq c, scalar_eq m, scalar_eq e]
  exact gate_eval_constants ..

private theorem zeroSlack_eval (s : Layout) (b : Tensor Bounds) (w : Tensor (Data s))
    (ε σ : ℝ) (z : Tensor (Vec s.chart.parameters)) (y h : Space) :
    (zeroSlack s).eval (args s b w ε z σ y h) = args s b w 0 z σ y h := by
  change Tuple.cons b (.cons w (.cons (r0 (((0 : ℤ) : ℝ)))
    (.cons z (.cons (r0 σ) (.cons (vectorTensor y) (.cons (vectorTensor h) .nil)))))) = _
  rw [Int.cast_zero]
  rfl

private def gate (out : Tuple Tensor [R0,R0,R0]) : ℝ :=
  max 0 (out.get .here scalarIndex) * max 0 (out.get (.next .here) scalarIndex) *
    max 0 (out.get (.next (.next .here)) scalarIndex)

private theorem gate_pos {out : Tuple Tensor [R0,R0,R0]} (h : Positive (n := 3) out) :
    0 < gate out := by
  cases out with | cons a tail =>
  cases tail with | cons b tail =>
  cases tail with | cons c tail =>
  cases tail
  exact mul_pos (mul_pos (h.1.trans_le (le_max_right ..)) (h.2.1.trans_le (le_max_right ..)))
    (h.2.2.1.trans_le (le_max_right ..))

private theorem gated_eval (s : Layout) (b : Tensor Bounds) (w : Tensor (Data s))
    (ε σ : ℝ) (z : Tensor (Vec s.chart.parameters)) (y h : Space) :
    Positive (n := 1) ((gatedLower s).eval (args s b w ε z σ y h)) ↔
      0 < gate ((lowerDomain s).eval (args s b w ε z σ y h)) *
        ((lower s).eval (args s b w 0 z σ y h)).get .here scalarIndex + ε := by
  rw [gatedLower, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pairMaps_eval,
    TensorMap.pipeMaps_eval, zeroSlack_eval s b w ε σ z y h]
  let d := (lowerDomain s).eval (args s b w ε z σ y h)
  let L := (lower s).eval (args s b w 0 z σ y h)
  change Positive (n := 1) (gatedResidual.eval (d.append (L.append (.cons (r0 ε) .nil)))) ↔ _
  change _ ↔ 0 < gate d * L.get .here scalarIndex + ε
  cases d with
  | cons a tail =>
    cases tail with
    | cons b tail =>
      cases tail with
      | cons c tail =>
        cases tail
        cases L with
        | cons l tail =>
          cases tail
          exact gate_eval a b c l (r0 ε)

private theorem one_positive {out : Tuple Tensor [R0]}
    (h : allPositive [[]] out) : Positive (n := 1) out := by
  cases out with | cons a tail =>
  cases tail
  exact ⟨h.1 scalarIndex, trivial⟩

private theorem seven_positive {out : Tuple Tensor [R0,R0,R0,R0,R0,R0,R0]}
    (h : allPositive [[],[],[],[],[],[],[]] out) : Positive (n := 7) out := by
  cases out with | cons r tail =>
  cases tail with | cons a tail =>
  cases tail with | cons b tail =>
  cases tail with | cons gap tail =>
  cases tail with | cons l tail =>
  cases tail with | cons u tail =>
  cases tail with | cons m tail =>
  cases tail
  exact ⟨h.1 scalarIndex, h.2.1 scalarIndex, h.2.2.1 scalarIndex, h.2.2.2.1 scalarIndex,
    h.2.2.2.2.1 scalarIndex, h.2.2.2.2.2.1 scalarIndex, h.2.2.2.2.2.2.1 scalarIndex, trivial⟩

private theorem lower_slack (s : Layout) (b : Tensor Bounds) (w : Tensor (Data s))
    (ε σ : ℝ) (z : Tensor (Vec s.chart.parameters)) (y h : Space) :
    Positive (n := 1) ((lower s).eval (args s b w ε z σ y h)) ↔
      0 < ((lower s).eval (args s b w 0 z σ y h)).get .here scalarIndex + ε := by
  let q : Fin s.chart.parameters → ℝ := fun i => project s w z (vecCoord i)
  have hq : project s w z = fun u => q (u 0) := by
    funext u
    have hu : vecCoord (u 0) = u := by
      funext i
      exact Fin.cases rfl (fun j => Fin.elim0 j) i
    exact congrArg (project s w z) hu.symm
  rw [positive_one, lower_value s b w ε σ z y h q hq, lower_value s b w 0 σ z y h q hq, add_zero]

set_option maxHeartbeats 700000 in
/-- Project a passing larger witness to the nontriviality tests. The lifting
hypothesis identifies the same bounds, shift table and ordinary query seeds. -/
theorem passes_of_blockCheck (s : Layout) (b : Tensor Bounds) (w : Tensor (Data s))
    (project : TensorMap (P :: ts) (Inputs s)) (big : Tensor P)
    (lift : ∀ ε : ℝ, 0 < ε → ∀ (z : Tensor (Vec s.chart.parameters)) (σ : ℝ) (y h : Space),
      ∃ x : Tuple Tensor ts, project.eval (.cons big x) = args s b w ε z σ y h ∧
        (blockCheck s project).Mem big x) :
    Passes s b w := by
  have checks (ε : ℝ) (he : 0 < ε) (z : Tensor (Vec s.chart.parameters)) (σ : ℝ) (y h : Space) :
      let p := args s b w ε z σ y h
      Positive (n := 7) ((budgets s).eval p) ∧ Positive (n := 1) ((upper s).eval p) ∧
        Positive (n := 1) ((gatedLower s).eval p) := by
    obtain ⟨x, hx, check⟩ := lift ε he z σ y h
    simp only [blockCheck, Region.inter_mem] at check
    obtain ⟨hb, hu, hl⟩ := check
    unfold Region.Mem at hb hu hl
    simp only [TensorMap.pipeMaps_eval, hx] at hb hu hl
    exact ⟨seven_positive hb, one_positive hu, one_positive hl⟩
  intro ε hε z σ y h
  obtain ⟨hb, hu, _⟩ := checks ε hε z σ y h
  refine ⟨hb, hu, ?_⟩
  intro within
  let G := gate ((lowerDomain s).eval (args s b w ε z σ y h))
  have hG : 0 < G := gate_pos within
  have hg := (gated_eval s b w (G*ε) σ z y h).1 (checks (G*ε) (mul_pos hG hε) z σ y h).2.2
  have gate_eq : gate ((lowerDomain s).eval (args s b w (G*ε) z σ y h)) = G := by
    rw [lowerDomain, TensorMap.pipeMaps_eval]
    change gate (lowerDomainResidual.eval (.cons b (.cons (r0 σ) (.cons (vectorTensor y) .nil)))) = G
    unfold G
    rw [lowerDomain, TensorMap.pipeMaps_eval]
    rfl
  rw [gate_eq, ← mul_add] at hg
  exact (lower_slack s b w ε σ z y h).2 ((mul_pos_iff_of_pos_left hG).1 hg)

end
end AlpogeBuckmaster.Translation.Nontriviality
