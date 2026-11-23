import Certificate.AdjointDefectCentreSecants
import Translation.AdjointDefectSecantSamples
import Translation.AdjointDefectCentreSecantLimits
import Translation.PotentialCylEval
import Translation.AdjointDefectPotential

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode Breakdown Breakdown.AdjointDefect Filter
open ShiftEnclosure (vectorTensor)
open PotentialEvaluation (sumVectors_eval)
open private repeatScalar diagonal reverseStep centralSecond axisSecond secantBase secantStep from Certificate.AdjointDefectCentreSecants
open private to_vector_tuple from Translation.AdjointDefectPotential
open private gate gate_eq from Auxiliary.DefectFields
open private sum_coord from Translation.DefectFieldsCoordinates
open private scalar_sum from Translation.PotentialCoordinates
open scoped Topology

noncomputable section
set_option maxHeartbeats 950000

def pressureGradientDifference (f : Space → ℝ) (y : Space) (h : ℝ) : Space :=
  ∑ i : Fin 3, ((f (y+h • unitVector i)-f y)/h) • unitVector i

private theorem pressureDifference_coord (f : Space → ℝ) (y : Space) (h : ℝ) (i : Fin 3) :
    pressureGradientDifference f y h i = (f (y+h • unitVector i)-f y)/h := by
  rw [pressureGradientDifference, sum_coord]
  simp [PiLp.smul_apply, smul_eq_mul, unitVector, EuclideanSpace.single, PiLp.single_apply, mul_ite]

private theorem repeatScalar_eval (x : ℝ) :
    repeatScalar.eval (.cons (fun _ => x) .nil) =
      .cons (vectorTensor (WithLp.toLp 2 (fun _ => x))) .nil := by
  apply to_vector_tuple
  intro i
  change (∑ _ : Coord [], x) = x
  simp only [scalar_sum]

private theorem diagonal_eval (a : Tensor (Mat 3 3)) (i : Fin 3) :
    (diagonal.eval (.cons a .nil)).get .here (vecCoord i) = a (pairCoord i i) := by
  change (∑ u : Coord [3,3], a u * gate i (u 0) * gate i (u 1)) = _
  rw [sumMatrix]
  change (∑ j : Fin 3, ∑ k : Fin 3, a (pairCoord j k) * gate i j * gate i k) = _
  simp [gate_eq, mul_ite]

theorem pressureGradientSecant_eval (f : TensorMap [P,R0,Vec 3] [R0]) (w : Tensor P)
    (σ : ℝ) (F : Space → ℝ) (y : Space) (h : ℝ)
    (atPoint : ∀ x, f.eval (fieldPoint w σ x) = .cons (fun _ => F x) .nil) :
    (pressureGradientSecant f).eval (secantQuery w σ y h) =
      .cons (vectorTensor (pressureGradientDifference F y h)) .nil := by
  let G (x : Space) : Space := WithLp.toLp 2 (fun _ => F x)
  have val (x : Space) : (f.pipeMaps repeatScalar).eval (fieldPoint w σ x) = .cons (vectorTensor (G x)) .nil := by
    rw [TensorMap.pipeMaps_eval, atPoint]
    exact repeatScalar_eval _
  apply to_vector_tuple
  intro i
  rw [pressureGradientSecant, TensorMap.pipeMaps_eval, fieldSecants_tuple_eval _ _ _ G _ _ val,
    diagonal_eval, pressureDifference_coord]
  have idx : pairCoord i i 1 = i := rfl
  simp [secant, G, idx, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem pressureGradientDifference_tendsto (F : Space → ℝ) (y : Space) (hF : DifferentiableAt ℝ F y) :
    Tendsto (pressureGradientDifference F y) (𝓝[>] (0 : ℝ)) (𝓝 (gradientAt F y)) := by
  unfold pressureGradientDifference gradientAt
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  have deriv := (hF.hasFDerivAt.hasLineDerivAt (unitVector i)).tendsto_slope_zero_right
  exact (show Tendsto (fun h : ℝ => (F (y+h • unitVector i)-F y)/h)
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ F y (unitVector i))) by
        simpa [div_eq_mul_inv, mul_comm, smul_eq_mul] using deriv).smul_const _

private theorem reverseStep_eval (w : Tensor P) (σ : ℝ) (y : Space) (h : ℝ) :
    (reverseStep P).eval (secantQuery w σ y h) = secantQuery w σ y (-h) := by
  change Tuple.cons w (.cons (a := R0) (fun _ => σ) (.cons (vectorTensor y)
    (.cons (a := R0) (fun _ => ∑ _ : Coord [], -h) .nil))) = _
  simp only [scalar_sum, secantQuery]

private theorem centralSecond_eval (p b n : Space) (h : ℝ) (i : Fin 3) :
    (centralSecond.eval (.cons (vectorTensor p) (.cons (vectorTensor b)
      (.cons (vectorTensor n) (.cons (fun _ => h) .nil))))).get .here (vecCoord i) =
      (((h^2)⁻¹ : ℝ) • (p-(2 : ℝ) • b+n)) i := by
  change (∑ a : Coord [3], ∑ c : Coord [3], ∑ d : Coord [3], ∑ _ : Coord [],
    ((p (a 0)-2*b (c 0)+n (d 0))/h^2)*gate i (a 0)*gate i (c 0)*gate i (d 0)) = _
  simp_rw [scalar_sum, sumVector]
  change (∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
    ((p a-2*b c+n d)/h^2)*gate i a*gate i c*gate i d) = _
  simp [gate_eq, mul_ite, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.add_apply,
    div_eq_mul_inv, mul_comm]
  ring

attribute [local irreducible] centralSecond secantBase secantStep moveAxis reverseStep

private theorem axisSecond_eval (f : TensorMap [P,R0,Vec 3] [Vec 3]) (w : Tensor P)
    (σ : ℝ) (F : Space → Space) (y : Space) (h : ℝ)
    (atPoint : ∀ x, f.eval (fieldPoint w σ x) = .cons (vectorTensor (F x)) .nil)
    (i j : Fin 3) :
    ((axisSecond f j).eval (secantQuery w σ y h)).get .here (vecCoord i) =
      centralDifference F y (unitVector j) h i := by
  have base : (secantBase P).eval (secantQuery w σ y h) = fieldPoint w σ y := by unfold secantBase; rfl
  have step : (secantStep P).eval (secantQuery w σ y h) = .cons (fun _ => h) .nil := by unfold secantStep; rfl
  simp only [axisSecond, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, reverseStep_eval,
    moveAxis_eval, base, step, atPoint, Tuple.append]
  exact centralSecond_eval _ _ _ _ _

theorem laplacianSecant_eval (f : TensorMap [P,R0,Vec 3] [Vec 3]) (w : Tensor P)
    (σ : ℝ) (F : Space → Space) (y : Space) (h : ℝ)
    (atPoint : ∀ x, f.eval (fieldPoint w σ x) = .cons (vectorTensor (F x)) .nil) :
    (laplacianSecant f).eval (secantQuery w σ y h) =
      .cons (vectorTensor (laplacianDifference F y h)) .nil := by
  apply to_vector_tuple
  intro i
  rw [laplacianSecant, sumVectors_eval, ← Fin.sum_univ_def, laplacianDifference, sum_coord]
  apply Finset.sum_congr rfl
  intro j _
  exact axisSecond_eval f w σ F y h atPoint i j

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
