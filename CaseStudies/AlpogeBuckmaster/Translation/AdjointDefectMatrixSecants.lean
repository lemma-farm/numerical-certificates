import Certificate.AdjointDefectMatrixSecants
import Translation.AdjointDefectSecantSamples
import Translation.PotentialCylEval

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure
open NumericalCertificates RealNode Breakdown AdjointDefect Filter
open ShiftEnclosure (vectorTensor)
open PotentialEvaluation (sumVectors_eval)
open private tuple_one from Translation.PotentialCylEval
open private sum_coord from Translation.DefectFieldsCoordinates
open scoped Topology
noncomputable section

set_option maxHeartbeats 600000

private theorem extractColumn_eval (j : Fin 3) (A : Space →L[ℝ] Space) :
    (extractColumn j).eval (.cons (matrixTensor A) .nil) =
      .cons (vectorTensor (A (unitVector j))) .nil := by
  rw [tuple_one ((extractColumn j).eval _)]
  apply congrArg (fun v : Tensor (Vec 3) => Tuple.cons v .nil)
  funext u
  let i := u 0
  let δ (a b : Fin 3) := ((if ((a.val : ℤ)-b.val)=0 then 1 else 0 : ℤ) : ℝ)
  have hδ (a b : Fin 3) : δ a b = if a=b then 1 else 0 := by
    simp [δ, sub_eq_zero, Fin.ext_iff, apply_ite]
  change (∑ a : Coord [3,3], δ (a 1) j * (A (unitVector (a 1))) (a 0) * δ i (a 0)) = _
  rw [sumMatrix]
  change (∑ a : Fin 3, ∑ b : Fin 3, δ b j * (A (unitVector b)) a * δ i a) = _
  simp [hδ, mul_ite, ite_mul, vectorTensor, i]

private theorem extractSecant_eval (j : Fin 3) (s : Fin 3 → Space) (i : Fin 3) :
    ((extractColumn j).eval (.cons (a := Mat 3 3) (fun u => s (u 1) (u 0)) .nil)).get .here
      (vecCoord i) = s j i := by
  let δ (a b : Fin 3) := ((if ((a.val : ℤ)-b.val)=0 then 1 else 0 : ℤ) : ℝ)
  have hδ (a b : Fin 3) : δ a b = if a=b then 1 else 0 := by
    simp [δ, sub_eq_zero, Fin.ext_iff, apply_ite]
  change (∑ a : Coord [3,3], δ (a 1) j * s (a 1) (a 0) * δ i (a 0)) = _
  rw [sumMatrix]
  change (∑ a : Fin 3, ∑ b : Fin 3, δ b j * s b a * δ i a) = _
  simp [hδ, mul_ite, ite_mul]

def matrixDivergenceDifference (F : Space → Space →L[ℝ] Space) (y : Space) (h : ℝ) : Space :=
  ∑ i : Fin 3, secant (fun y => F y (unitVector i)) y h i

attribute [local irreducible] matrixDivergenceSecant fieldSecants extractColumn

/-- The raw matrix samples are contracted exactly as the paper's divergence. -/
theorem matrixDivergenceSecant_eval (f : TensorMap [P,R0,Vec 3] [Mat 3 3]) (w : Tensor P)
    (σ : ℝ) (F : Space → Space →L[ℝ] Space) (y : Space) (h : ℝ)
    (sample : ∀ x, f.eval (fieldPoint w σ x) = .cons (matrixTensor (F x)) .nil) :
    ((matrixDivergenceSecant f).eval (secantQuery w σ y h)) =
      .cons (vectorTensor (matrixDivergenceDifference F y h)) .nil := by
  rw [tuple_one ((matrixDivergenceSecant f).eval _)]
  apply congrArg (fun v : Tensor (Vec 3) => Tuple.cons v .nil)
  funext u
  let a := u 0
  have hu : u = vecCoord a := by
    funext j
    exact Fin.cases rfl (fun b => Fin.elim0 b) j
  rw [hu]
  rw [matrixDivergenceSecant, sumVectors_eval, ← Fin.sum_univ_def]
  unfold matrixDivergenceDifference
  change (∑ i : Fin 3, (((fieldSecants (f.pipeMaps (extractColumn i))).pipeMaps (extractColumn i)).eval
    (secantQuery w σ y h)).get .here (vecCoord a)) =
      (∑ i : Fin 3, secant (fun x => F x (unitVector i)) y h i) a
  rw [sum_coord]
  apply Finset.sum_congr rfl
  intro i _
  have sampleColumn (x : Space) : (f.pipeMaps (extractColumn i)).eval (fieldPoint w σ x) =
      .cons (vectorTensor (F x (unitVector i))) .nil := by
    rw [TensorMap.pipeMaps_eval, sample]
    exact extractColumn_eval _ _
  rw [TensorMap.pipeMaps_eval, fieldSecants_tuple_eval _ _ _ _ _ _ sampleColumn]
  exact extractSecant_eval _ _ _

/-- When the flux is differentiable at the point, its Cartesian matrix
differences converge to the paper's contracted derivative. -/
theorem matrixDivergenceDifference_tendsto (F : Space → Space →L[ℝ] Space) (y : Space)
    (hd : DifferentiableAt ℝ F y) :
    Tendsto (matrixDivergenceDifference F y) (𝓝[>] (0 : ℝ)) (𝓝 (matrixDivergence F y)) := by
  unfold matrixDivergenceDifference matrixDivergence
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  let ev := ContinuousLinearMap.apply ℝ Space (unitVector i)
  have e := ev.hasFDerivAt.comp y hd.hasFDerivAt
  have lim := (e.hasLineDerivAt (unitVector i)).tendsto_slope_zero_right
  exact lim

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
