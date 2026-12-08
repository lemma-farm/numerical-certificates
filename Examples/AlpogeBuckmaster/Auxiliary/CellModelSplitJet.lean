import Certificate.CellModelSplit
import Auxiliary.FarFieldVort
import Auxiliary.ShiftPoints
import Translation.DefectFieldsCoordinates

namespace AlpogeBuckmaster.Translation.CellModelSplit
open NumericalCertificates RealNode DefectFields Breakdown Breakdown.CertCell Breakdown.CoerciveWeak
open private curlStep strainStep from Certificate.CellModelSplit
open private tensorAlt from Auxiliary.FarFieldVort
open private gate sum_mul_gate from Auxiliary.DefectFields
open private withVars restrictIndex from NumericalCertificates.DSL
open private sumPositions from NumericalCertificates.Real
open private sum_coord from Translation.DefectFieldsCoordinates

noncomputable section

/-- The row is the output component and the column is the direction of the map. -/
def coordinateMatrix (G : Space →L[ℝ] Space) : Tensor J3 :=
  fun u => G (unitVector (u 1)) (u 0)

private theorem curlStep_eval (G : Slot Γ J3) (env : Tuple Tensor Γ) (i : Fin 3) :
    (curlStep G).eval env (vecCoord i) =
      ∑ a : Fin 3, ∑ b : Fin 3, tensorAlt i a b * env.get G (pairCoord b a) := by
  trans ∑ u : Coord [3,3], tensorAlt i (u 1) (u 0) * env.get G u
  · simp only [curlStep, withVars, Step.eval, selectTensors, sumPositions]
    refine Finset.sum_congr rfl fun u _ => ?_
    change (((i.val : ℤ) : ℝ) - ((u 1).val : ℤ)) *
      ((((u 1).val : ℤ) : ℝ) - ((u 0).val : ℤ)) *
      ((((u 0).val : ℤ) : ℝ) - (i.val : ℤ)) / 2 * env.get G u = _
    simp [tensorAlt]
  · rw [sumMatrix, Finset.sum_comm]
    rfl

private theorem curlVec_coord (G : Space →L[ℝ] Space) (i : Fin 3) :
    curlVec G i = ∑ a : Fin 3, ∑ b : Fin 3, alternatingSymbol i a b * G (unitVector a) b := by
  simp [curlVec, sum_coord, PiLp.smul_apply, smul_eq_mul, unitVector, PiLp.single_apply, mul_ite]

/-- The tensor contraction computes the author's curl in Cartesian components. -/
theorem curl_eval (G : Space →L[ℝ] Space) :
    curl.eval (.cons (coordinateMatrix G) .nil) =
      .cons (ShiftEnclosure.vectorTensor (curlVec G)) .nil := by
  change Tuple.cons ((curlStep .here).eval (.cons (coordinateMatrix G) .nil)) .nil = _
  apply congrArg (fun v : Tensor V3 => Tuple.cons v .nil)
  funext u
  have hu : vecCoord (u 0) = u := by
    funext j
    exact Fin.cases rfl (fun j => Fin.elim0 j) j
  rw [← hu, curlStep_eval]
  change (∑ a : Fin 3, ∑ b : Fin 3, tensorAlt (u 0) a b * G (unitVector a) b) =
    curlVec G (u 0)
  rw [curlVec_coord]
  rfl

private theorem strainStep_eval (G : Slot Γ J3) (env : Tuple Tensor Γ) (i j : Fin 3) :
    (strainStep G).eval env (pairCoord i j) =
      (env.get G (pairCoord i j) + env.get G (pairCoord j i)) / 2 := by
  trans ∑ u : Coord [3,3], ∑ v : Coord [3,3],
    ((env.get G u + env.get G v) / 2) * gate i (u 0) * gate j (u 1) *
      gate j (v 0) * gate i (v 1)
  · simp only [strainStep, withVars, restrictIndex, indexEq, Expr.fromInteger,
      Step.eval, selectTensors, sumPositions]
    iterate 2
      refine Finset.sum_congr rfl fun _ _ => ?_
    rfl
  · simp_rw [sumMatrix]
    change (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
      ((env.get G (pairCoord a b) + env.get G (pairCoord c d)) / 2) *
        gate i a * gate j b * gate j c * gate i d) = _
    simp only [sum_mul_gate]

private theorem inner_unit (v : Space) (i : Fin 3) : inner ℝ v (unitVector i) = v i := by
  simpa only [EuclideanSpace.basisFun_apply, unitVector] using
    EuclideanSpace.inner_basisFun_real (Fin 3) v i

private theorem adjoint_coord (G : Space →L[ℝ] Space) (i j : Fin 3) :
    G.adjoint (unitVector j) i = G (unitVector i) j := by
  calc
    _ = inner ℝ (G.adjoint (unitVector j)) (unitVector i) := (inner_unit _ _).symm
    _ = inner ℝ (unitVector j) (G (unitVector i)) := G.adjoint_inner_left _ _
    _ = _ := (real_inner_comm _ _).trans (inner_unit _ _)

/-- Symmetrizing the coordinate matrix computes the symmetric continuous linear map. -/
theorem strain_eval (G : Space →L[ℝ] Space) :
    strain.eval (.cons (coordinateMatrix G) .nil) =
      .cons (coordinateMatrix ((1/2 : ℝ) • (G + G.adjoint))) .nil := by
  change Tuple.cons ((strainStep .here).eval (.cons (coordinateMatrix G) .nil)) .nil = _
  apply congrArg (fun v : Tensor J3 => Tuple.cons v .nil)
  funext u
  have hu : pairCoord (u 0) (u 1) = u := by
    funext j
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) j
  rw [← hu, strainStep_eval]
  change (G (unitVector (u 1)) (u 0) + G (unitVector (u 0)) (u 1)) / 2 =
    ((1/2 : ℝ) • (G + G.adjoint)) (unitVector (u 1)) (u 0)
  simp only [smul_apply, add_apply, PiLp.smul_apply,
    PiLp.add_apply, smul_eq_mul, adjoint_coord]
  ring

end
end AlpogeBuckmaster.Translation.CellModelSplit
