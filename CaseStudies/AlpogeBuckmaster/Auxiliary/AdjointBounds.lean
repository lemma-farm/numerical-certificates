import Auxiliary.StiffNorm
import Certificate.Adjoint
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.Adjoint

open NumericalCertificates RealNode Breakdown CertReduction
open private gate gate_eq from Auxiliary.StiffNorm
open private sumPositions lookup from NumericalCertificates.Real
open private withInputs inputRefs liftRefs withBound withVars restrictIndex scalarSlot from NumericalCertificates.DSL
noncomputable section

def frozenArguments (d : ExtendedCertificateData k) (r : ModelFormNumbers)
    (K : Space →L[ℝ] Space) (u : Space) (ε : ℝ) :
    Tuple Tensor [Mat 3 3, Vec 3, R0, R0, R0, R0, R0] :=
  .cons (fun o => K (unitVector (o 1)) (o 0))
    (.cons (fun o => u (o 0)) (.cons (fun _ => r.strainLower)
      (.cons (fun _ => r.gradCubic) (.cons (fun _ => d.weight)
        (.cons (fun _ => d.modelFormBound) (.cons (fun _ => ε) .nil))))))

private theorem inner_matrix (K : Space →L[ℝ] Space) (u : Space) :
    (∑ i, ∑ j, u i * K (unitVector j) i * u j) = inner ℝ (K u) u := by
  have hu : (∑ j, u j • unitVector j) = u := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, unitVector] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr u
  have hKu : K u = ∑ j, u j • K (unitVector j) := by
    rw [← hu, map_sum]
    simp only [map_smul]
    rw [hu]
  rw [hKu, sum_inner, Finset.sum_comm]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem frozen_strainSign_eval (d : ExtendedCertificateData k) (r : ModelFormNumbers)
    (K : Space →L[ℝ] Space) (u : Space) (ε : ℝ) (o : Coord []) :
    (frozen.eval (frozenArguments d r K u ε)).get .here o = r.strainLower + ε := by
  simp only [frozen, frozenArguments, withInputs, inputRefs, liftRefs, withBound, withVars,
    scalarSlot, TensorMap.eval, Step.eval, selectTensors, sumPositions, Expr.eval, Tuple.get, lookup]
  simp [Coord]

theorem frozen_cubicSign_eval (d : ExtendedCertificateData k) (r : ModelFormNumbers)
    (K : Space →L[ℝ] Space) (u : Space) (ε : ℝ) (o : Coord []) :
    (frozen.eval (frozenArguments d r K u ε)).get (.next .here) o = r.gradCubic + ε := by
  simp only [frozen, frozenArguments, withInputs, inputRefs, liftRefs, withBound, withVars,
    scalarSlot, TensorMap.eval, Step.eval, selectTensors, sumPositions, Expr.eval, Tuple.get, lookup]
  simp [Coord]

theorem frozen_pointwise_eval (d : ExtendedCertificateData k) (r : ModelFormNumbers)
    (K : Space →L[ℝ] Space) (u : Space) (ε : ℝ) (o : Coord []) :
    (frozen.eval (frozenArguments d r K u ε)).get (.next (.next .here)) o =
      inner ℝ (K u) u + r.strainLower * ‖u‖ ^ 2 + ε := by
  simp only [frozen, frozenArguments, withInputs, inputRefs, liftRefs, withBound, withVars,
    scalarSlot, TensorMap.eval, selectTensors, Tuple.get]
  conv_lhs => dsimp only [Step.eval, sumPositions, selectTensors, Expr.eval, lookup, Tuple.get, restrictIndex,
    indexEq, Expr.fromInteger, HAdd.hAdd, Add.add, HMul.hMul, Mul.mul, HSub.hSub, Sub.sub, HPow.hPow]
  simp only [Tuple.get, sumMatrix, sumVector]
  simp [Coord]
  rw [← inner_matrix, EuclideanSpace.real_norm_sq_eq]
  apply congrArg (fun a : ℝ => a + ε)
  apply congrArg₂ (fun a b : ℝ => a + b)
  · change (∑ i : Fin 3, ∑ j : Fin 3, ∑ v : Fin 3, ∑ w : Fin 3,
      u (vecCoord v 0) * K (unitVector (pairCoord i j 1)) (pairCoord i j 0) * u (vecCoord w 0) *
        (if ((pairCoord i j 0).val : ℤ) - (vecCoord v 0).val = 0 then (1 : ℝ) else 0) *
        (if ((pairCoord i j 1).val : ℤ) - (vecCoord w 0).val = 0 then (1 : ℝ) else 0)) = _
    have first (i j : Fin 3) : pairCoord i j 0 = i := rfl
    have second (i j : Fin 3) : pairCoord i j 1 = j := rfl
    have entry (i : Fin 3) : vecCoord i 0 = i := rfl
    simp [first, second, entry, sub_eq_zero, ← Fin.ext_iff, mul_ite]
  · rfl

theorem frozen_sum_eval (d : ExtendedCertificateData k) (r : ModelFormNumbers)
    (K : Space →L[ℝ] Space) (u : Space) (ε : ℝ) (o : Coord []) :
    (frozen.eval (frozenArguments d r K u ε)).get (.next (.next (.next .here))) o =
      d.modelFormBound - (r.strainLower / d.weight +
        2 / Real.sqrt 3 * r.gradCubic / (2 * Real.sqrt d.weight)) + ε := by
  simp only [frozen, frozenArguments, withInputs, inputRefs, liftRefs, withBound, withVars,
    scalarSlot, TensorMap.eval, selectTensors, Tuple.get]
  dsimp only [Step.eval, sumPositions, selectTensors, Expr.eval, lookup, Tuple.get,
    HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, HMul.hMul, Mul.mul, HDiv.hDiv, Div.div, OfNat.ofNat]
  simp only [Tuple.get, Int.cast_natCast]
  simp [Coord]
  exact add_comm ε _

private def activeFlag (d : ExtendedCertificateData k) (i : Fin k) : ℤ :=
  if i ∈ d.adjointSet then 1 else 0

private def cubicFlag (r : AdjointQuadNumbers k) (i : Fin k) : ℤ :=
  if r.cubicForm i then 1 else 0

def quadraticArguments (d : ExtendedCertificateData k) (r : AdjointQuadNumbers k) (ε : ℝ) :
    Tuple Tensor [Flags k, Flags k, Vec k, Vec k, R0, R0] :=
  .cons (fun o => activeFlag d (o 0))
    (.cons (fun o => cubicFlag r (o 0)) (.cons (fun o => r.sizeNum (o 0))
      (.cons (fun o => d.adjointQuad (o 0)) (.cons (fun _ => d.weight)
        (.cons (fun _ => ε) .nil)))))

private def zeroFlag (a : ℤ) : ℝ := ((if a = 0 then 1 else 0 : ℤ) : ℝ)

theorem quadratic_sign_eval (d : ExtendedCertificateData k) (r : AdjointQuadNumbers k)
    (ε : ℝ) (i : Fin k) :
    ((quadratic k).eval (quadraticArguments d r ε)).get .here (vecCoord i) =
      (if i ∈ d.adjointSet then r.sizeNum i else 0) + ε := by
  change (∑ a : Coord [k], ∑ z : Coord [k], ∑ _ : Coord [],
    (ε + (1 - zeroFlag (activeFlag d (a 0))) * r.sizeNum (z 0)) * gate i (a 0) * gate i (z 0)) = _
  simp_rw [sumVector]
  change (∑ a : Fin k, ∑ z : Fin k, ∑ _ : Coord [],
    (ε + (1 - zeroFlag (activeFlag d a)) * r.sizeNum z) * gate i a * gate i z) = _
  by_cases hi : i ∈ d.adjointSet <;>
    simp [Coord, gate_eq, mul_ite, zeroFlag, activeFlag, hi, add_comm]

theorem quadratic_bound_eval (d : ExtendedCertificateData k) (r : AdjointQuadNumbers k)
    (ε : ℝ) (i : Fin k) :
    ((quadratic k).eval (quadraticArguments d r ε)).get (.next .here) (vecCoord i) =
      (if i ∈ d.adjointSet then d.adjointQuad i - adjointQuadCoeff d.weight (r.cubicForm i) * r.sizeNum i
        else 0) + ε := by
  let coeff (c : ℤ) := (1 - zeroFlag c) * (2 / Real.sqrt 3 / d.weight) +
    zeroFlag c * ((1 / Real.sqrt (2 * Real.pi * (2 * Real.sqrt d.weight))) / Real.sqrt d.weight)
  change (∑ a : Coord [k], ∑ c : Coord [k], ∑ z : Coord [k], ∑ h : Coord [k],
    ∑ _ : Coord [], ∑ _ : Coord [],
    (ε + (1 - zeroFlag (activeFlag d (a 0))) *
      (d.adjointQuad (h 0) - coeff (cubicFlag r (c 0)) * r.sizeNum (z 0))) *
        gate i (a 0) * gate i (c 0) * gate i (z 0) * gate i (h 0)) = _
  simp_rw [sumVector]
  change (∑ a : Fin k, ∑ c : Fin k, ∑ z : Fin k, ∑ h : Fin k, ∑ _ : Coord [], ∑ _ : Coord [],
    (ε + (1 - zeroFlag (activeFlag d a)) *
      (d.adjointQuad h - coeff (cubicFlag r c) * r.sizeNum z)) *
        gate i a * gate i c * gate i z * gate i h) = _
  by_cases hi : i ∈ d.adjointSet <;> cases hc : r.cubicForm i <;>
    simp [Coord, gate_eq, mul_ite, zeroFlag, activeFlag, cubicFlag, hi, hc, coeff,
      adjointQuadCoeff, supBoundFactor, add_comm]

end
end AlpogeBuckmaster.Translation.Adjoint
