import Auxiliary.ComplexCoordinates
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.ComplexNode
open NumericalCertificates RealNode CoordinateEvaluation
open private withInputs inputRefs liftRefs withBound withVars restrictIndex scalarSlot from NumericalCertificates.DSL
open private hermitian conj from Certificate.ComplexNode
open private sumPositions lookup from NumericalCertificates.Real
noncomputable section

structure RowsTables (n pos neg : Nat) where
  input : Tensor (CMat n n)
  base : Tensor (CMat n n)
  pivots : Tensor (Flags n)
  pivotValue : Tensor (Vec n)
  plusCols : Tensor (CMat n pos)
  minusCols : Tensor (CMat n neg)
  E : Tensor (Mat n n)
  F : Tensor (Mat n n)
  weight : Tensor (Vec n)
  radius : Tensor (Vec n)

def RowsTables.args (d : RowsTables n pos neg) (ε : ℝ) :
    Tuple Tensor [CMat n n, CMat n n, Flags n, Vec n, CMat n pos, CMat n neg,
      Mat n n, Mat n n, Vec n, Vec n, R0] :=
  .cons d.input (.cons d.base (.cons d.pivots (.cons d.pivotValue
    (.cons d.plusCols (.cons d.minusCols (.cons d.E (.cons d.F
      (.cons d.weight (.cons d.radius (.cons (fun _ => ε) .nil))))))))))

def RowsTables.eval (d : RowsTables n pos neg) (ε : ℝ) :
    Tuple Tensor [Vec n, Mat n n, Mat n n, Vec n] :=
  (rows n pos neg).eval (d.args ε)

def RowsTables.pivot (d : RowsTables n pos neg) (i : Fin n) : Prop :=
  d.pivots (vecCoord i) ≠ 0

instance (d : RowsTables n pos neg) (i : Fin n) : Decidable (d.pivot i) :=
  inferInstanceAs (Decidable (d.pivots (vecCoord i) ≠ 0))

/-- Entry of the complex remainder after removing the pivot and signed Gram terms. -/
def RowsTables.remainder (d : RowsTables n pos neg) (i j : Fin n) : ℂ :=
  d.input (pairCoord i j)
    - ((if i = j ∧ d.pivot i then d.pivotValue (vecCoord i) else 0 : ℝ) : ℂ)
    - (∑ c : Fin pos, d.plusCols (pairCoord i c) * star (d.plusCols (pairCoord j c)))
    + (∑ c : Fin neg, d.minusCols (pairCoord i c) * star (d.minusCols (pairCoord j c)))
    - d.base (pairCoord i j)

private def complexGate (i j : Fin n) : ℂ := ((CoordinateEvaluation.gate i j : ℝ) : ℂ)

private theorem complexGate_eq (i j : Fin n) : complexGate i j = if i = j then 1 else 0 := by
  simp [complexGate, gate_cast, apply_ite]

private theorem sum_complex_gate_matrix (f : Coord [m,n] → ℂ) (i : Fin m) (j : Fin n) :
    (∑ u, f u * complexGate i (rowAxis u) * complexGate j (colAxis u)) = f (pairCoord i j) := by
  rw [sumMatrix]
  change (∑ a : Fin m, ∑ b : Fin n, f (pairCoord a b) * complexGate i a * complexGate j b) = _
  simp [complexGate_eq, mul_ite]

private theorem sum_complex_gate_vector (f : Coord [n] → ℂ) (i : Fin n) :
    (∑ u, f u * complexGate i (axis u)) = f (vecCoord i) := by
  rw [sumVector]
  change (∑ a : Fin n, f (vecCoord a) * complexGate i a) = _
  simp [complexGate_eq, mul_ite]

private def gram (columns : Tensor (CMat n k)) (o : Coord [n,n]) : ℂ :=
  ∑ u : Coord [n,k], ∑ v : Coord [n,k],
    columns u * star (columns v) * complexGate (rowAxis o) (rowAxis u) *
      complexGate (colAxis o) (rowAxis v) * complexGate (colAxis u) (colAxis v)

private theorem gram_eval (columns : Tensor (CMat n k)) (i j : Fin n) :
    gram columns (pairCoord i j) =
      ∑ c : Fin k, columns (pairCoord i c) * star (columns (pairCoord j c)) := by
  unfold gram
  simp_rw [sumMatrix]
  change (∑ a : Fin n, ∑ c : Fin k, ∑ b : Fin n, ∑ e : Fin k,
    columns (pairCoord a c) * star (columns (pairCoord b e)) *
      complexGate i a * complexGate j b * complexGate c e) = _
  simp [complexGate_eq, mul_ite, Finset.sum_ite_irrel]

private def remainderRaw (d : RowsTables n pos neg) (G H : Tensor (CMat n n)) (o : Coord [n,n]) : ℂ :=
  ∑ a : Coord [n,n], ∑ p : Coord [n], ∑ v : Coord [n], ∑ g : Coord [n,n], ∑ h : Coord [n,n],
    ∑ b : Coord [n,n],
      (d.input a - (((CoordinateEvaluation.gate (rowAxis o) (colAxis o) : ℝ) *
        (1 - (delta (d.pivots p) : ℝ)) * d.pivotValue v : ℝ) : ℂ)
        - G g + H h - d.base b) *
        complexGate (rowAxis o) (rowAxis a) * complexGate (colAxis o) (colAxis a) *
        complexGate (rowAxis o) (axis p) * complexGate (rowAxis o) (axis v) *
        complexGate (rowAxis o) (rowAxis g) * complexGate (colAxis o) (colAxis g) *
        complexGate (rowAxis o) (rowAxis h) * complexGate (colAxis o) (colAxis h) *
        complexGate (rowAxis o) (rowAxis b) * complexGate (colAxis o) (colAxis b)

private def remainderStep (d : RowsTables n pos neg) : Tensor (CMat n n) :=
  remainderRaw d (gram d.plusCols) (gram d.minusCols)

private theorem pivot_diag (d : RowsTables n pos neg) (i j : Fin n) :
    (CoordinateEvaluation.gate i j : ℝ) * (1 - (delta (d.pivots (vecCoord i)) : ℝ)) *
      d.pivotValue (vecCoord i) =
        if i = j ∧ d.pivot i then d.pivotValue (vecCoord i) else 0 := by
  by_cases hij : i = j
  · subst j
    by_cases hp : d.pivots (vecCoord i) = 0 <;> simp [gate_cast, delta, hp, RowsTables.pivot]
  · simp [gate_cast, hij]

private theorem remainderStep_eval (d : RowsTables n pos neg) (i j : Fin n) :
    remainderStep d (pairCoord i j) = d.remainder i j := by
  unfold remainderStep remainderRaw RowsTables.remainder
  simp_rw [sum_complex_gate_matrix, sum_complex_gate_vector]
  rw [sum_complex_gate_matrix]
  change d.input (pairCoord i j) -
    (((CoordinateEvaluation.gate i j : ℝ) * (1 - (delta (d.pivots (vecCoord i)) : ℝ)) *
      d.pivotValue (vecCoord i) : ℝ) : ℂ) -
    gram d.plusCols (pairCoord i j) + gram d.minusCols (pairCoord i j) - d.base (pairCoord i j) = _
  rw [pivot_diag, gram_eval, gram_eval]

private def costsRaw (d : RowsTables n pos neg) (R : Tensor (CMat n n)) (o : Coord [n]) : ℝ :=
  ∑ r : Coord [n,n], ∑ e : Coord [n,n], ∑ f : Coord [n,n], ∑ w : Coord [n],
    (Real.sqrt ((R r).re ^ 2 + (R r).im ^ 2) + d.E e + d.F f) / d.weight w *
      (CoordinateEvaluation.gate (axis o) (rowAxis r) : ℝ) *
      (CoordinateEvaluation.gate (axis o) (rowAxis e) : ℝ) *
      (CoordinateEvaluation.gate (colAxis r) (colAxis e) : ℝ) *
      (CoordinateEvaluation.gate (axis o) (rowAxis f) : ℝ) *
      (CoordinateEvaluation.gate (colAxis r) (colAxis f) : ℝ) *
      (CoordinateEvaluation.gate (colAxis r) (axis w) : ℝ)

private def costs (d : RowsTables n pos neg) : Tensor (Vec n) := costsRaw d (remainderStep d)

private theorem costs_eval (d : RowsTables n pos neg) (i : Fin n) :
    costs d (vecCoord i) =
      ∑ j : Fin n, (‖d.remainder i j‖ + d.E (pairCoord i j) + d.F (pairCoord i j)) / d.weight (vecCoord j) := by
  unfold costs costsRaw
  have magnitude (z : ℂ) : Real.sqrt (z.re ^ 2 + z.im ^ 2) = ‖z‖ := by
    simp [Complex.norm_def, Complex.normSq_apply, pow_two]
  simp_rw [magnitude]
  simp_rw [sum_gate_vec, sumMatrix]
  change (∑ a : Fin n, ∑ j : Fin n, ∑ b : Fin n, ∑ k : Fin n, ∑ c : Fin n, ∑ l : Fin n,
    (‖remainderStep d (pairCoord a j)‖ + d.E (pairCoord b k) + d.F (pairCoord c l)) /
      d.weight (vecCoord j) * (CoordinateEvaluation.gate i a : ℝ) *
      (CoordinateEvaluation.gate i b : ℝ) * (CoordinateEvaluation.gate j k : ℝ) *
      (CoordinateEvaluation.gate i c : ℝ) * (CoordinateEvaluation.gate j l : ℝ)) = _
  simp [gate_cast, mul_ite, Finset.sum_ite_irrel, remainderStep_eval]

-- Share the intermediate DSL tensors while checking their denotations one step at a time.
open Lean Meta Elab Tactic in
local elab "name_row_steps" : tactic => do
  let mut goal ← getMainGoal
  for name in [`positiveGram, `negativeGram, `rowRemainder, `rowCosts] do
    goal ← goal.withContext do
      let target ← goal.getType
      let isStep := fun e : Lean.Expr => e.isAppOfArity ``Step.eval 4
      let some step := target.find? (fun e => isStep e && !(e.getAppArgs.any fun a => (a.find? isStep).isSome)) |
        throwError "expected a row computation"
      let type ← inferType step
      let body ← withLocalDeclD name type fun tensor => do
        let target := target.replace fun e => if e == step then some tensor else none
        pure (target.abstract #[tensor])
      let wrapped := Lean.Expr.letE name type step body false
      let (_, next) ← (← goal.replaceTargetDefEq wrapped).intro1P
      pure next
  replaceMainGoal [goal]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
/-- The fourth residual of `rows` is the weighted bound with positive slack. -/
theorem rowBound_eval (d : RowsTables n pos neg) (ε : ℝ) (i : Fin n) :
    (d.eval ε).get (.next (.next (.next .here))) (vecCoord i) =
      (d.radius (vecCoord i) - d.weight (vecCoord i) *
        ∑ j : Fin n, (‖d.remainder i j‖ + d.E (pairCoord i j) + d.F (pairCoord i j)) /
          d.weight (vecCoord j)) + ε := by
  simp only [RowsTables.eval, RowsTables.args, rows, hermitian, conj, withInputs, inputRefs, liftRefs,
    withBound, withVars, restrictIndex, scalarSlot, TensorMap.eval, selectTensors, Tuple.get]
  name_row_steps
  have hp : positiveGram = gram d.plusCols := rfl
  have hn : negativeGram = gram d.minusCols := rfl
  have hr : rowRemainder = remainderRaw d positiveGram negativeGram := by
    dsimp only [rowRemainder]
    generalize positiveGram = G
    generalize negativeGram = H
    funext o
    simp only [remainderRaw, Step.eval, sumPositions]
    iterate 6
      apply Finset.sum_congr rfl
      intro _ _
    simp only [↓lookup, ↓selectTensors, ↓Tuple.get, ↓Expr.eval, indexEq, isZero,
      Expr.fromInteger, HAdd.hAdd, HSub.hSub, HMul.hMul, Add.add, Sub.sub, Mul.mul,
      Neg.neg, complexGate, CoordinateEvaluation.gate, delta, rowAxis, colAxis, axis]
    rfl
  have hc : rowCosts = costsRaw d rowRemainder := by
    dsimp only [rowCosts]
    generalize rowRemainder = R
    funext o
    simp only [costsRaw, Step.eval, sumPositions]
    iterate 4
      apply Finset.sum_congr rfl
      intro _ _
    simp only [↓lookup, ↓selectTensors, ↓Tuple.get, ↓Expr.eval, indexEq,
      Expr.fromInteger, Expr.magnitude, HAdd.hAdd, HMul.hMul, HDiv.hDiv, HPow.hPow,
      Add.add, Mul.mul, Div.div, CoordinateEvaluation.gate, delta, rowAxis, colAxis, axis]
    rfl
  change (∑ w : Coord [n], ∑ r : Coord [n], ∑ c : Coord [n], ∑ _ : Coord [],
    (d.radius r - d.weight w * rowCosts c + ε) *
      (CoordinateEvaluation.gate i (axis w) : ℝ) *
      (CoordinateEvaluation.gate i (axis r) : ℝ) *
      (CoordinateEvaluation.gate i (axis c) : ℝ)) = _
  simp_rw [sum_scalar, sum_gate_vec]
  rw [hc, hr, hp, hn]
  exact congrArg (fun c : ℝ => d.radius (vecCoord i) - d.weight (vecCoord i) * c + ε) (costs_eval d i)

end
end AlpogeBuckmaster.Translation.ComplexNode
