import Batteries.Tactic.OpenPrivate
import Certificate.Offset
import Auxiliary.StiffNorm

namespace AlpogeBuckmaster.Translation.Offset
open NumericalCertificates RealNode
open private gate gate_eq from Auxiliary.StiffNorm
open private sumPositions lookup from NumericalCertificates.Real
open private withInputs inputRefs liftRefs withBound withVars restrictIndex scalarSlot from NumericalCertificates.DSL
noncomputable section

def affineArguments (q : Fin k → ℝ) (c : ℝ) (freq m : Fin k → ℝ) (tm : Fin k → Fin k → ℝ) :
    Tuple Tensor [Vec k, R0, Vec k, Vec k, Mat k k] :=
  .cons (fun u => q (u 0)) (.cons (fun _ => c) (.cons (fun u => freq (u 0))
    (.cons (fun u => m (u 0)) (.cons (fun u => tm (u 0) (u 1)) .nil))))

theorem affine_frequency (q : Fin k → ℝ) (c : ℝ) (freq m : Fin k → ℝ)
    (tm : Fin k → Fin k → ℝ) (o : Coord []) :
    ((affine k).eval (affineArguments q c freq m tm)).get .here o = c + ∑ i, q i * freq i := by
  simp only [affine, affineArguments, withInputs, inputRefs, liftRefs, withBound, withVars, restrictIndex,
    scalarSlot, TensorMap.eval, Step.eval, selectTensors, sumPositions, indexEq, Expr.fromInteger,
    HSub.hSub, Sub.sub, Expr.eval, Tuple.get, lookup, sumVector]
  simp [Coord, vecCoord]
  change (∑ i : Fin k, ∑ j : Fin k, q i * freq j * gate i j) = _
  simp [gate_eq, mul_ite]

theorem affine_multiplier (q : Fin k → ℝ) (c : ℝ) (freq m : Fin k → ℝ)
    (tm : Fin k → Fin k → ℝ) (j : Fin k) :
    ((affine k).eval (affineArguments q c freq m tm)).get (.next .here) (vecCoord j) =
      m j + ∑ i, q i * tm i j := by
  let mq (j : Fin k) := ∑ u : Coord [k], ∑ v : Coord [k,k],
    q (u 0) * tm (v 0) (v 1) * gate (u 0) (v 0) * gate j (v 1)
  have h (l : Fin k) : mq l = ∑ i, q i * tm i l := by
    dsimp only [mq]
    simp_rw [sumVector, sumMatrix]
    change (∑ i : Fin k, ∑ h : Fin k, ∑ a : Fin k, q i * tm h a * gate i h * gate l a) = _
    simp [gate_eq, mul_ite]
  change (∑ u : Coord [k], ∑ v : Coord [k],
    (m (u 0) + mq (v 0)) * gate j (u 0) * gate j (v 0)) = _
  simp_rw [sumVector]
  change (∑ i : Fin k, ∑ l : Fin k, (m i + mq l) * gate j i * gate j l) = _
  simp [gate_eq, mul_ite, h]

end
end AlpogeBuckmaster.Translation.Offset
