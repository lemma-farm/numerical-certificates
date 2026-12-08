import Certificate.AdjointDefectDensity
import Translation.AdjointDefectEnclosure
import Auxiliary.ModeCoverMeasurable
import Translation.DefectFieldsCoordinates

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure
open NumericalCertificates RealNode Breakdown Breakdown.AdjointDefect MeasureTheory
open ShiftEnclosure (vectorTensor normSq_eval)
open private inner_coord from Translation.DefectFieldsCoordinates

noncomputable section

set_option maxHeartbeats 800000

def matrixTensor (A : Space →L[ℝ] Space) : Tensor (Mat 3 3) :=
  fun u => (A (unitVector (u 1))) (u 0)

def pinMatrices (A : Fin k → Space →L[ℝ] Space) : Tensor (PinMatrices k) :=
  fun u => (A (u 0) (unitVector (u 2))) (u 1)

/-- The flux table in the potential series is already Cartesian. Its raw
entries can be fed straight to the Frobenius density program. -/
theorem matrixTensor_fluxMap (A : Breakdown.CertCell.GivenShape.ShapeParams)
    (F : Breakdown.PotentialShape.PotentialSeries) (σ : ℝ) (y : Space) :
    matrixTensor (Breakdown.PotentialShape.fluxMap A F σ y) =
      fun u => Breakdown.PotentialShape.fluxEntry A F σ y (u 0) (u 1) := by
  funext u
  unfold matrixTensor Breakdown.PotentialShape.fluxMap
  change (Matrix.toEuclideanLin (Matrix.of fun a b => Breakdown.PotentialShape.fluxEntry A F σ y a b)
    (unitVector (u 1))) (u 0) = _
  simp [Matrix.toLpLin_apply, unitVector, EuclideanSpace.single]

private theorem matSq_coordinates (A : Space →L[ℝ] Space) :
    (∑ a : Fin 3, ∑ b : Fin 3, (A (unitVector b) a)^2) = matSq A := by
  simp_rw [matSq, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_comm

theorem matrixDensity_eval (A : Space →L[ℝ] Space) (o : Coord []) :
    (matrixDensity.eval (.cons (matrixTensor A) .nil)).get .here o = matSq A := by
  change (∑ u : Coord [3,3], (A (unitVector (u 1)) (u 0))^2) = _
  rw [sumMatrix]
  exact matSq_coordinates A

theorem weightedDensity_eval (position field : Space) (o : Coord []) :
    (weightedDensity.eval (.cons (vectorTensor position) (.cons (vectorTensor field) .nil))).get .here o =
      ‖position‖^2 * ‖field‖^2 := by
  let args : Tuple Tensor [Vec 3,Vec 3] := .cons (vectorTensor position) (.cons (vectorTensor field) .nil)
  let radiusSq := (ShiftEnclosure.normSq (.here : Slot [Vec 3,Vec 3] _)).eval args
  let fieldSq := (ShiftEnclosure.normSq (.next (.next .here) : Slot (R0 :: [Vec 3,Vec 3]) _)).eval
    (.cons radiusSq args)
  change (∑ p : Coord [], ∑ f : Coord [], radiusSq p * fieldSq f) = _
  have hp (u : Coord []) : radiusSq u = ‖position‖^2 :=
    normSq_eval .here args position (fun _ => rfl) u
  have hf (u : Coord []) : fieldSq u = ‖field‖^2 :=
    normSq_eval (.next (.next .here)) (.cons radiusSq args) field (fun _ => rfl) u
  simp [Coord, hp, hf]

private theorem sumPin (f : Coord [k,3,3] → ℝ) :
    (∑ u, f u) = ∑ l : Fin k, ∑ a : Fin 3, ∑ b : Fin 3, f (Fin.cases l (pairCoord a b)) := by
  let e : Fin k × Coord [3,3] ≃ Coord [k,3,3] :=
    { toFun := fun ⟨l, u⟩ => Fin.cases l u
      invFun := fun u => ⟨u 0, fun j => u j.succ⟩
      left_inv := fun _ => rfl
      right_inv := fun u => by funext i; exact Fin.cases rfl (fun _ => rfl) i }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp_rw [sumMatrix]
  rfl

private def gate (i j : Fin n) : ℝ :=
  ((if (i.val : ℤ) - j.val = 0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_eq (i j : Fin n) : gate i j = if i = j then 1 else 0 := by
  simp [gate, sub_eq_zero, Fin.ext_iff.symm, apply_ite]

/-- The pin roundoff row evaluates the Frobenius energy of the pointwise
difference of the two matrix families. -/
theorem pinRoundDensity_eval (A B : Fin k → Space →L[ℝ] Space) (o : Coord []) :
    ((pinRoundDensity k).eval (.cons (pinMatrices A) (.cons (pinMatrices B) .nil))).get .here o =
      ∑ l, matSq (A l - B l) := by
  change (∑ u : Coord [k,3,3], ∑ v : Coord [k,3,3],
    (pinMatrices A u - pinMatrices B v)^2 * gate (u 0) (v 0) * gate (u 1) (v 1) *
      gate (u 2) (v 2)) = _
  simp_rw [sumPin]
  change (∑ l : Fin k, ∑ a : Fin 3, ∑ b : Fin 3, ∑ j : Fin k, ∑ i : Fin 3, ∑ h : Fin 3,
    ((A l (unitVector b)) a - (B j (unitVector h)) i)^2 * gate l j * gate a i * gate b h) = _
  simp_rw [gate_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact matSq_coordinates (A l - B l)

theorem densityVector_eval (x : ℝ) (i : Fin 3) :
    (densityVector.eval (.cons (fun _ => x) .nil)).get .here (vecCoord i) =
      if i = 0 then Real.sqrt x else 0 := by
  change (∑ _ : Coord [], gate i 0 * Real.sqrt x) = _
  simp [Coord, gate_eq, ite_mul]

private theorem transpose_coordinates (A : Space →L[ℝ] Space) (Z : Space) (i : Fin 3) :
    transposeApply A Z i = ∑ j : Fin 3, A (unitVector i) j * Z j := by
  let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i
  change p (∑ j, inner ℝ (A (unitVector j)) Z • unitVector j) = _
  rw [map_sum]
  simp only [map_smul]
  change (∑ j, inner ℝ (A (unitVector j)) Z * (unitVector j) i) = _
  simp only [unitVector, EuclideanSpace.single, PiLp.single, PiLp.toLp_apply, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact inner_coord _ _

theorem transposeVector_eval (A : Space →L[ℝ] Space) (Z : Space) (i : Fin 3) :
    (transposeVector.eval (.cons (matrixTensor A) (.cons (vectorTensor Z) .nil))).get .here (vecCoord i) =
      transposeApply A Z i := by
  change (∑ u : Coord [3,3], ∑ v : Coord [3],
    matrixTensor A u * Z (v 0) * gate i (u 1) * gate (u 0) (v 0)) = _
  simp_rw [sumMatrix, sumVector]
  change (∑ a : Fin 3, ∑ b : Fin 3, ∑ j : Fin 3,
    A (unitVector b) a * Z j * gate i b * gate a j) = _
  simp only [gate_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  simpa only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] using (transpose_coordinates A Z i).symm

/-- The energy map for a free tangent computes the actual transpose
contraction and applies the paper's spatial radius weight. -/
theorem freeDualDensity_eval (y Z : Space) (A : Space →L[ℝ] Space) (o : Coord []) :
    (freeDualDensity.eval (.cons (vectorTensor y) (.cons (matrixTensor A) (.cons (vectorTensor Z) .nil)))).get .here o =
      ‖y‖^2 * ‖transposeApply A Z‖^2 := by
  simp only [freeDualDensity, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  let v := transposeVector.eval (.cons (matrixTensor A) (.cons (vectorTensor Z) .nil))
  change (weightedDensity.eval ((.cons (vectorTensor y) .nil : Tuple Tensor [Vec 3]).append v)).get .here o = _
  have hv : v = .cons (vectorTensor (transposeApply A Z)) .nil := by
    have coord (i : Fin 3) : v.get .here (vecCoord i) = transposeApply A Z i :=
      transposeVector_eval A Z i
    generalize v = xs at coord ⊢
    cases xs with | cons value rest =>
    cases rest
    congr 1
    funext u
    have eq : u = vecCoord (u 0) := by
      funext a
      exact Fin.cases rfl (fun b => Fin.elim0 b) a
    exact (congrArg value eq).trans (coord (u 0))
  rw [hv]
  exact weightedDensity_eval _ _ o

/-- Build a radial row from a scalar DSL density, with its cap, knots, and
heights still read from the candidate tensor. -/
def EnergyLayout.withDensity (s : EnergyLayout P m k) (f : TensorMap [P,Vec k,R0,Vec 3] [R0]) :
    EnergyLayout P m k :=
  {s with sample := f.pipeMaps densityVector}

theorem density_sample_eq (s : EnergyLayout P m k) (f : TensorMap [P,Vec k,R0,Vec 3] [R0])
    (w : Tensor P) (q : Fin k → ℝ) (σ : ℝ) (y : Space) (x : ℝ)
    (h : f.eval (sampleArgs w q σ y) = .cons (fun _ => x) .nil) (hx : 0 ≤ x) :
    ‖sampleVector (s.withDensity f) w q σ y‖^2 = x := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have entry (i : Fin 3) :
      sampleVector (s.withDensity f) w q σ y i = if i = 0 then Real.sqrt x else 0 := by
    unfold sampleVector EnergyLayout.withDensity
    rw [show WithLp.toLp 2
      (fun i => ((f.pipeMaps densityVector).eval (sampleArgs w q σ y)).get .here (vecCoord i)) i =
        ((f.pipeMaps densityVector).eval (sampleArgs w q σ y)).get .here (vecCoord i) from rfl,
      TensorMap.pipeMaps_eval, h, densityVector_eval]
  simp_rw [entry, apply_ite (fun a : ℝ => a^2), zero_pow (by decide : 2 ≠ 0)]
  simp [Real.sq_sqrt hx]

private theorem scalar_tuple (t : Tuple Tensor [R0]) (x : ℝ)
    (h : ∀ o, t.get .here o = x) : t = .cons (fun _ => x) .nil := by
  cases t with | cons field tail =>
  cases tail
  exact congrArg (fun a : Tensor R0 => (Tuple.cons a .nil : Tuple Tensor [R0])) (funext h)

theorem matrix_sample_eq (s : EnergyLayout P m k)
    (field : TensorMap [P, Vec k, R0, Vec 3] [Mat 3 3]) (w : Tensor P) (q : Fin k → ℝ)
    (σ : ℝ) (y : Space) (A : Space →L[ℝ] Space)
    (h : field.eval (sampleArgs w q σ y) = .cons (matrixTensor A) .nil) :
    ‖sampleVector (s.withDensity (field.pipeMaps matrixDensity)) w q σ y‖^2 = matSq A := by
  apply density_sample_eq
  · rw [TensorMap.pipeMaps_eval, h]
    exact scalar_tuple _ _ (matrixDensity_eval A)
  · exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem weighted_sample_eq (s : EnergyLayout P m k)
    (field : TensorMap [P, Vec k, R0, Vec 3] [Vec 3, Vec 3]) (w : Tensor P) (q : Fin k → ℝ)
    (σ : ℝ) (y R : Space)
    (h : field.eval (sampleArgs w q σ y) = .cons (vectorTensor y) (.cons (vectorTensor R) .nil)) :
    ‖sampleVector (s.withDensity (field.pipeMaps weightedDensity)) w q σ y‖^2 = ‖y‖^2 * ‖R‖^2 := by
  apply density_sample_eq
  · rw [TensorMap.pipeMaps_eval, h]
    exact scalar_tuple _ _ (weightedDensity_eval y R)
  · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem pinRound_sample_eq (s : EnergyLayout P m k)
    (fields : TensorMap [P, Vec k, R0, Vec 3] [PinMatrices k, PinMatrices k])
    (w : Tensor P) (q : Fin k → ℝ) (σ : ℝ) (y : Space)
    (A B : Fin k → Space →L[ℝ] Space)
    (h : fields.eval (sampleArgs w q σ y) = .cons (pinMatrices A) (.cons (pinMatrices B) .nil)) :
    ‖sampleVector (s.withDensity (fields.pipeMaps (pinRoundDensity k))) w q σ y‖^2 =
      ∑ l, matSq (A l - B l) := by
  apply density_sample_eq
  · rw [TensorMap.pipeMaps_eval, h]
    exact scalar_tuple _ _ (pinRoundDensity_eval A B)
  · exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- Coordinate measurability of a packed vector evaluator, with candidate
and parameter fixed and the spacetime coordinates as the only variables. -/
theorem vectorProgram_measurable (f : TensorMap [P,Vec k,R0,Vec 3] [Vec 3])
    (w : Tensor P) (q : Fin k → ℝ) :
    Measurable (fun p : ℝ × Space => WithLp.toLp 2
      (fun i : Fin 3 => (f.eval (sampleArgs w q p.1 p.2)).get .here (vecCoord i))) := by
  apply (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp
  apply measurable_pi_iff.mpr
  intro i
  apply f.measurable_eval_at (fun p : ℝ × Space => sampleArgs w q p.1 p.2) _ .here (vecCoord i)
  intro t slot u
  cases slot with
  | here => exact measurable_const
  | next slot =>
    cases slot with
    | here => exact measurable_const
    | next slot =>
      cases slot with
      | here => exact measurable_fst
      | next slot =>
        cases slot with
        | here =>
          exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (u 0)).measurable.comp measurable_snd
        | next impossible => nomatch impossible

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
