import Auxiliary.ParameterDomain
import Auxiliary.StiffNorm
import Certificate.Adjoint
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.Adjoint

open NumericalCertificates RealNode Breakdown
open Breakdown.AdjointDefect (AdjointDefectEntry)
open private flag from Auxiliary.ParameterDomain
open private gate gate_eq from Auxiliary.StiffNorm
open private sumPositions lookup from NumericalCertificates.Real
open private withInputs inputRefs liftRefs withBound withVars restrictIndex scalarSlot from NumericalCertificates.DSL
open private potentialDefect from Certificate.Adjoint
noncomputable section

def totalArguments (d : ExtendedCertificateData k) (j : Fin k) (r : AdjointDefectEntry k)
    (ε : ℝ) : Tuple Tensor [R0, R0, R0, R0, R0, Flags k, Vec k, Vec k, Vec k, Vec k,
      Vec k, Vec k, Vec k, R0, R0, R0, R0, R0, R0, R0, R0] :=
  .cons (fun _ => d.weight)
    (.cons (fun _ => r.centreNumbers.theta)
    (.cons (fun _ => r.centreNumbers.phiGrad)
    (.cons (fun _ => r.centreNumbers.flux)
    (.cons (fun _ => r.centreNumbers.remainder)
    (.cons (fun u => flag r.fittedSet (u 0))
    (.cons (fun u => r.coordBound (u 0))
    (.cons (fun u => (r.fittedNumbers (u 0)).theta)
    (.cons (fun u => (r.fittedNumbers (u 0)).phiGrad)
    (.cons (fun u => (r.fittedNumbers (u 0)).flux)
    (.cons (fun u => (r.fittedNumbers (u 0)).remainder)
    (.cons (fun u => r.freeWeight (u 0))
    (.cons (fun u => r.periodRate (u 0))
    (.cons (fun _ => r.freeValue)
    (.cons (fun _ => r.freeDual)
    (.cons (fun _ => r.timeDual)
    (.cons (fun _ => r.pinError)
    (.cons (fun _ => r.pinCoefNorm)
    (.cons (fun _ => r.pinRound)
    (.cons (fun _ => d.adjointDefect j)
    (.cons (fun _ => ε) .nil))))))))))))))))))))

private def fittedGate (A : Finset (Fin k)) (i : Fin k) : ℝ :=
  if flag A i = 0 then 1 else 0

private theorem fittedGate_eq (A : Finset (Fin k)) (i : Fin k) :
    fittedGate A i = if i ∈ A then 0 else 1 := by
  by_cases h : i ∈ A <;> simp [fittedGate, flag, h]

private def indexGate (i j : Fin k) : ℝ :=
  if (i.val : ℤ) - j.val = 0 then 1 else 0

private theorem indexGate_eq (i j : Fin k) : indexGate i j = if i = j then 1 else 0 := by
  simpa [indexGate, gate, apply_ite] using gate_eq i j

private theorem asFilter (A : Finset (Fin k)) : A = Finset.univ.filter (· ∈ A) := by
  ext i
  simp

private def fit (w : ℝ) (r : AdjointDefectEntry k) : ℝ :=
  ∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k, ∑ d : Fin k, ∑ e : Fin k, ∑ f : Fin k,
    (1 - fittedGate r.fittedSet a) * r.coordBound b *
      Real.sqrt ((r.fittedNumbers c).theta ^ 2 +
        (w * (r.fittedNumbers d).phiGrad + (r.fittedNumbers e).flux +
          (r.fittedNumbers f).remainder) ^ 2 / w) *
      indexGate a b * indexGate a c * indexGate a d * indexGate a e * indexGate a f

private theorem fit_eq (w : ℝ) (r : AdjointDefectEntry k) :
    fit w r = ∑ i ∈ r.fittedSet, r.coordBound i * AdjointDefect.potentialDefect w (r.fittedNumbers i) := by
  simp only [fit, indexGate_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  conv_rhs => rw [asFilter r.fittedSet, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ r.fittedSet <;> simp [fittedGate_eq, h, AdjointDefect.potentialDefect]

private def freeSq (r : AdjointDefectEntry k) : ℝ :=
  ∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
    fittedGate r.fittedSet a * (r.coordBound b ^ 2 / r.freeWeight c) * indexGate a b * indexGate a c

private theorem freeSq_eq (r : AdjointDefectEntry k) :
    freeSq r = ∑ i ∈ r.fittedSetᶜ, r.coordBound i ^ 2 / r.freeWeight i := by
  simp only [freeSq, indexGate_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  conv_rhs => rw [asFilter r.fittedSetᶜ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ r.fittedSet <;> simp [fittedGate_eq, h]

private def rates (r : AdjointDefectEntry k) : ℝ :=
  ∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
    fittedGate r.fittedSet a * Real.sqrt (r.periodRate b ^ 2) * r.coordBound c * indexGate a b * indexGate a c

private theorem rates_eq (r : AdjointDefectEntry k) :
    rates r = ∑ i ∈ r.fittedSetᶜ, |r.periodRate i| * r.coordBound i := by
  simp only [rates, indexGate_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  conv_rhs => rw [asFilter r.fittedSetᶜ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ r.fittedSet <;> simp [fittedGate_eq, h, Real.sqrt_sq_eq_abs]

/-- The tensor sums select the fitted entries and charge free coordinates on their complement. -/
theorem total_eval (d : ExtendedCertificateData k) (j : Fin k) (r : AdjointDefectEntry k)
    (ε : ℝ) (o : Coord []) :
    ((total k).eval (totalArguments d j r ε)).get .here o =
      d.adjointDefect j - (r.defectSum d.weight + r.pinCharge d.weight) + ε := by
  simp only [total, totalArguments, withInputs, inputRefs, liftRefs, withBound, withVars, restrictIndex,
    scalarSlot, TensorMap.eval, selectTensors, Tuple.get]
  dsimp only [Step.eval, sumPositions, selectTensors, Expr.eval, lookup, Tuple.get, potentialDefect,
    HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, HMul.hMul, Mul.mul, HDiv.hDiv, Div.div,
    HPow.hPow, OfNat.ofNat, isZero, indexEq, Expr.fromInteger, Expr.magnitude]
  simp only [Tuple.get, sumVector]
  simp [Coord]
  dsimp only [vecCoord, Fin.cases, OfNat.ofNat]
  change ε + (d.adjointDefect j -
    (AdjointDefect.potentialDefect d.weight r.centreNumbers + fit d.weight r +
      (Real.sqrt (freeSq r) * (r.freeValue + r.freeDual) + rates r * r.timeDual) / Real.sqrt d.weight +
      r.pinCharge d.weight)) = _
  simp only [fit_eq, freeSq_eq, rates_eq, AdjointDefectEntry.defectSum]
  exact add_comm _ _

end
end AlpogeBuckmaster.Translation.Adjoint
