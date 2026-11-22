import Auxiliary.ShiftPoints

namespace AlpogeBuckmaster.Translation.ShiftEnclosure
open NumericalCertificates RealNode MeasureTheory
noncomputable section

set_option maxHeartbeats 1800000

private def scalar (x : ℝ) : Tensor R0 := fun _ => x

private def origin : Coord [] := fun i => Fin.elim0 i

private def samples (s : Layout) (ε : ℝ)
    (z : Tensor (Vec s.chart.parameters)) (σ : ℝ) (y seed : Space3) : Tuple Tensor (Tests s) :=
  .cons (scalar ε) (.cons z (.cons (scalar σ) (.cons (vectorTensor y) (.cons (vectorTensor seed) .nil))))

/-- The two vector outputs are functions of the same packed coefficients,
projected parameter and time. Slack and displacement seed do not enter them. -/
def sampledDifferences (s : Layout) (w : Tensor (Data s)) (z : Tensor (Vec s.chart.parameters))
    (σ : ℝ) (x : Space3) : Tuple Tensor [Vec 3,Vec 3] :=
  let q := ((projectSeed s).eval (.cons w (.cons z .nil))).get .here
  (differences s).eval (.cons w (.cons q (.cons (scalar σ) (.cons (vectorTensor x) .nil))))

private def asVector (v : Tensor (Vec 3)) : Space3 := WithLp.toLp 2 (fun i => v (vecCoord i))

private theorem vector_repr (v : Tensor (Vec 3)) : vectorTensor (asVector v) = v := by
  funext u
  change v (vecCoord (u 0)) = v u
  apply congrArg v
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

def centreDifference (s : Layout) (w : Tensor (Data s)) (z : Tensor (Vec s.chart.parameters))
    (σ : ℝ) (x : Space3) : Space3 := asVector ((sampledDifferences s w z σ x).get .here)

def boxDifference (s : Layout) (w : Tensor (Data s)) (z : Tensor (Vec s.chart.parameters))
    (σ : ℝ) (x : Space3) : Space3 := asVector ((sampledDifferences s w z σ x).get (.next .here))

private theorem pair_repr (a : Tuple Tensor [Vec 3,Vec 3]) :
    a = .cons (vectorTensor (asVector (a.get .here)))
      (.cons (vectorTensor (asVector (a.get (.next .here)))) .nil) := by
  cases a with
  | cons v tail => cases tail with
    | cons u tail => cases tail; simp [Tuple.get, vector_repr]

private theorem evaluated_samples (s : Layout) (w : Tensor (Data s)) (ε : ℝ)
    (z : Tensor (Vec s.chart.parameters)) (σ : ℝ) (y seed : Space3) :
    let h := displacement (packedEntry w 0 (offStep s)) seed
    let c := centreDifference s w z σ
    let b := boxDifference s w z σ
    (evaluated s).eval (.cons w (samples s ε z σ y seed)) =
      .cons (vectorTensor (c y)) (.cons (vectorTensor (b y))
      (.cons (vectorTensor (c (y+h))) (.cons (vectorTensor (b (y+h)))
      (.cons w (.cons (scalar ε) (.cons (vectorTensor y) (.cons (scalar ‖h‖) .nil))))))) := by
  intro h c b
  simp only [evaluated, domain, samples, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  rw [positions_eval s w (scalar ε) (scalar σ) z y seed]
  have qrepr (a : Tuple Tensor [Vec s.chart.parameters]) : a = .cons (a.get .here) .nil := by
    cases a with | cons v tail => cases tail; rfl
  rw [qrepr ((projectSeed s).eval _)]
  change (sampledDifferences s w z σ y).append ((sampledDifferences s w z σ (y+h)).append
    (.cons w (.cons (scalar ε) (.cons (vectorTensor y) (.cons (scalar ‖h‖) .nil))))) = _
  rw [pair_repr (sampledDifferences s w z σ y), pair_repr (sampledDifferences s w z σ (y+h))]
  rfl

private def squareNorm (x : Space3) : Tensor R0 :=
  (normSq (.here : Slot [Vec 3] _)).eval (.cons (vectorTensor x) .nil)

private def squareDist (x y : Space3) : Tensor R0 :=
  (distance .here (.next .here)).eval (.cons (vectorTensor x) (.cons (vectorTensor y) .nil))

private def radialArg (x : Space3) : Tensor R0 := fun _ => ∑ i : Coord [], Real.sqrt (squareNorm x i)

private theorem sqrt_n (x : Space3) (u : Coord []) : Real.sqrt (squareNorm x u) = ‖x‖ := by
  rw [squareNorm, normSq_eval _ _ x (fun _ => rfl), Real.sqrt_sq (norm_nonneg _)]

private theorem sqrt_d (x y : Space3) (u : Coord []) : Real.sqrt (squareDist x y u) = ‖y-x‖ := by
  rw [squareDist, distance_eval _ _ _ x y (fun _ => rfl) (fun _ => rfl), Real.sqrt_sq (norm_nonneg _)]

private def localEnvelope (s : Layout) (w : Tensor (Data s)) (j : ℕ) (rad : Tensor R0) : Tensor R0 :=
  let block (i : ℕ) : Tensor (Vec (s.shells+2)) := (slice (.here : Slot [Data s] _) i).eval (.cons w .nil)
  (envelope s.shells (.next .here) (.next (.next .here)) .here).eval
    (.cons rad (.cons (block j) (.cons (block (offKnot s)) .nil)))

private theorem envelopeAt (s : Layout) (w : Tensor (Data s)) (j : ℕ) (y : Space3) (u : Coord []) :
    localEnvelope s w j (radialArg y) u = packedEnvelope s w j ‖y‖ := by
  have e : radialArg y = scalar ‖y‖ := by funext i; simp [radialArg, sqrt_n, Coord, scalar]
  rw [e, show u = origin from funext (fun i => Fin.elim0 i)]
  rfl

private theorem prepare_eval (s : Layout) (w : Tensor (Data s)) (c b c' b' y : Space3) (len ε : ℝ) :
    (prepareMargins s).eval (.cons (vectorTensor c) (.cons (vectorTensor b)
      (.cons (vectorTensor c') (.cons (vectorTensor b') (.cons w (.cons (scalar ε)
        (.cons (vectorTensor y) (.cons (scalar len) .nil)))))))) =
    .cons (scalar (packedEntry w 0 ScalarField.centreSup.column))
    (.cons (scalar (packedEntry w 0 ScalarField.boxSup.column))
    (.cons (scalar (packedEnvelope s w (offCentre s) ‖y‖))
    (.cons (scalar (packedEnvelope s w (offBox s) ‖y‖))
    (.cons (vectorTensor c) (.cons (vectorTensor b) (.cons (vectorTensor c') (.cons (vectorTensor b')
    (.cons (scalar len) (.cons (scalar ε) .nil))))))))) := by
  let entry (j : ℕ) := (readAt (.here : Slot [Data s] _) j).eval (.cons w .nil)
  have hv (j) : entry j = scalar (packedEntry w 0 j) := funext (readAt_eval _ _ _)
  have he (j) : localEnvelope s w j (radialArg y) = scalar (packedEnvelope s w j ‖y‖) :=
    funext (envelopeAt s w j y)
  rw [← hv, ← hv, ← he, ← he]
  rfl

private theorem margins_eval (c b c' b' : Space3) (cs bs ce be len ε : ℝ) :
    pointwiseMargins.eval
      (.cons (scalar cs) (.cons (scalar bs) (.cons (scalar ce) (.cons (scalar be)
      (.cons (vectorTensor c) (.cons (vectorTensor b) (.cons (vectorTensor c') (.cons (vectorTensor b')
      (.cons (scalar len) (.cons (scalar ε) .nil)))))))))) =
      .cons (scalar (cs - ‖c‖ + ε)) (.cons (scalar (bs - ‖b‖ + ε))
      (.cons (scalar (ce*len - ‖c'-c‖ + ε)) (.cons (scalar (be*len - ‖b'-b‖ + ε)) .nil))) := by
  let sup (x : Space3) (v : ℝ) : Tensor R0 := fun _ => ∑ i : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    (v - Real.sqrt (squareNorm x i) + ε)
  let grad (x x' : Space3) (v : ℝ) : Tensor R0 := fun _ => ∑ _ : Coord [], ∑ _ : Coord [],
    ∑ u : Coord [], ∑ _ : Coord [], (v*len - Real.sqrt (squareDist x x' u) + ε)
  have hs (x v) : sup x v = scalar (v - ‖x‖ + ε) := by
    funext o
    simp [sup, sqrt_n, Coord, scalar]
  have hg (x x' v) : grad x x' v = scalar (v*len - ‖x'-x‖ + ε) := by
    funext o
    simp [grad, sqrt_d, Coord, scalar]
  rw [← hs c cs, ← hs b bs, ← hg c c' ce, ← hg b b' be]
  rfl

-- Keep projection of a checked region from unfolding the entire composed program.
attribute [local irreducible] Region.Mem

private theorem sample_rows (s : Layout) (w : Tensor (Data s))
    (pass : ∀ x, (certificate s).premise.Mem w x → (certificate s).conclusion.Mem w x)
    (z : Tensor (Vec s.chart.parameters)) (σ : ℝ) (y seed : Space3) (ε : ℝ) (he : 0 < ε) :
    let h := displacement (packedEntry w 0 (offStep s)) seed
    let c := centreDifference s w z σ
    let b := boxDifference s w z σ
    0 < packedEntry w 0 ScalarField.centreSup.column - ‖c y‖ + ε ∧
    0 < packedEntry w 0 ScalarField.boxSup.column - ‖b y‖ + ε ∧
    0 < packedEnvelope s w (offCentre s) ‖y‖ * ‖h‖ - ‖c (y+h)-c y‖ + ε ∧
    0 < packedEnvelope s w (offBox s) ‖y‖ * ‖h‖ - ‖b (y+h)-b y‖ + ε := by
  let x := samples s ε z σ y seed
  have hp : (certificate s).premise.Mem w x := by
    unfold Region.Mem
    change (∀ _ : Coord [], 0 < ε) ∧ True
    exact ⟨fun _ => he, trivial⟩
  have rows : (pointwiseChecks s).Mem w x :=
    @And.right ((meshChecks s).Mem w x) ((pointwiseChecks s).Mem w x)
      (radial_checks_of_conclusion s w x (pass x hp))
  unfold Region.Mem at rows
  change allPositive [[],[],[],[]] ((pipeMaps (evaluated s) (pipeMaps (prepareMargins s) pointwiseMargins)).eval
    (.cons w (samples s ε z σ y seed))) at rows
  rw [TensorMap.pipeMaps_eval, TensorMap.pipeMaps_eval, evaluated_samples s w ε z σ y seed, prepare_eval, margins_eval] at rows
  exact ⟨rows.1 origin, rows.2.1 origin, rows.2.2.1 origin, rows.2.2.2.1 origin⟩

/-- The assembled certificate gives both uniform bounds and both whole-space
secant tests for the finite fields, at every parameter seed and time. -/
theorem bounds_of_shift_witness (s : Layout) (w : Tensor (Data s))
    (pass : ∀ x, (certificate s).premise.Mem w x → (certificate s).conclusion.Mem w x)
    (z : Tensor (Vec s.chart.parameters)) (σ : ℝ) :
    (∀ y, ‖centreDifference s w z σ y‖ ≤ packedEntry w 0 ScalarField.centreSup.column) ∧
    (∀ y, ‖boxDifference s w z σ y‖ ≤ packedEntry w 0 ScalarField.boxSup.column) ∧
    SecantCheck s w (offCentre s) (centreDifference s w z σ) ∧
    SecantCheck s w (offBox s) (boxDifference s w z σ) := by
  have weak (a b : ℝ) (check : ∀ ε : ℝ, 0 < ε → 0 < b-a+ε) : a ≤ b :=
    sub_nonneg.mp ((nonnegative_iff_positive_slack _).2 check)
  exact ⟨fun y => weak _ _ (fun ε he => (sample_rows s w pass z σ y 0 ε he).1),
    fun y => weak _ _ (fun ε he => (sample_rows s w pass z σ y 0 ε he).2.1),
    fun y seed ε he => (sample_rows s w pass z σ y seed ε he).2.2.1,
    fun y seed ε he => (sample_rows s w pass z σ y seed ε he).2.2.2⟩

end
end AlpogeBuckmaster.Translation.ShiftEnclosure
