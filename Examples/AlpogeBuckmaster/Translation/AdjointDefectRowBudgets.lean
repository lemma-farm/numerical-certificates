import Certificate.AdjointDefectRowBudgets
import Translation.AdjointDefectScalars
import Translation.FiniteMatrixMaps
import Translation.AdjointDefectEnclosure

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode Breakdown Breakdown.AdjointDefect Breakdown.CellReduction.Instantiation
open AdjointDefectScalars (Cap capMap_eval coordinateMap_eval weightMap_eval)
open private flag from Auxiliary.ParameterDomain
open private budgetData budgetSlack fittedFlags fittedCaps from Certificate.AdjointDefectRowBudgets
open private freeBudgetArgs_eval from Translation.AdjointDefectScalars
open private coordGate coordGate_eq from Translation.FiniteMatrixMaps
noncomputable section

set_option maxHeartbeats 900000

def rowCap (d : ExtendedCertificateData k) (j : Fin k) (r : AdjointDefectEntry k) : Cap → ℝ
  | .theta => r.centreNumbers.theta
  | .phiGrad => r.centreNumbers.phiGrad
  | .flux => r.centreNumbers.flux
  | .remainder => r.centreNumbers.remainder
  | .freeValue => r.freeValue
  | .freeDual => r.freeDual
  | .timeDual => r.timeDual
  | .pinError => r.pinError
  | .pinRound => r.pinRound
  | .pinCoefNorm => r.pinCoefNorm
  | .total => d.adjointDefect j

/-- The scalar tests use the same affine rates, pin coefficients, coordinate
radii, and energy caps as the decoded row. -/
structure BudgetMatches (b : BudgetLayout P k) (w : Tensor P)
    (d : ExtendedCertificateData k) (j : Fin k) (r : AdjointDefectEntry k) : Prop where
  cap : ∀ c, AdjointDefectScalars.cap b.scalars w j c = rowCap d j r c
  coordinate : AdjointDefectScalars.coordBound b.scalars w j = r.coordBound
  freeWeight : AdjointDefectScalars.freeWeight b.scalars w j = r.freeWeight
  fitted : r.fittedSet = ∅
  fittedNumbers : ∀ i, r.fittedNumbers i = ⟨0,0,0,0⟩
  weight : b.weight.eval (.cons w .nil) = .cons (fun _ => d.weight) .nil
  rate : b.rate.eval (.cons w .nil) = .cons (fun u => r.periodRate (u 0)) .nil
  pinCoef : (b.pinCoef j).eval (.cons w .nil) = .cons (fun u => r.pinCoef (u 0)) .nil
  coordRadius : b.coordRadius.eval (.cons w .nil) = .cons (fun u => coordRadius d (u 0)) .nil

private theorem zeroFlags_eval (w : Tensor P) (k : ℕ) (ε : ℝ) :
    (fittedFlags P k).eval (.cons w (.cons (fun _ => ε) .nil)) =
      .cons (a := Flags k) (fun _ => 0) .nil := rfl

private theorem zeroCaps_eval (w : Tensor P) (k : ℕ) (ε : ℝ) :
    (fittedCaps P k).eval (.cons w (.cons (fun _ => ε) .nil)) =
      .cons (a := Vec k) (fun _ => 0) (.cons (a := Vec k) (fun _ => 0)
        (.cons (a := Vec k) (fun _ => 0) (.cons (a := Vec k) (fun _ => 0) .nil))) := rfl

attribute [local irreducible] fittedFlags fittedCaps

theorem rowTotalArgs_eval (b : BudgetLayout P k) (w : Tensor P)
    (d : ExtendedCertificateData k) (j : Fin k) (r : AdjointDefectEntry k)
    (same : BudgetMatches b w d j r) (ε : ℝ) :
    (rowTotalArgs b j).eval (.cons w (.cons (fun _ => ε) .nil)) = Adjoint.totalArguments d j r ε := by
  have flagRow : (fun u : Coord [k] => flag r.fittedSet (u 0)) = fun _ => 0 := by
    funext u
    rw [same.fitted]
    unfold flag
    split
    next h => exact (Finset.notMem_empty _ h).elim
    next => rfl
  have capRow : r.fittedNumbers = fun _ => ⟨0,0,0,0⟩ := funext same.fittedNumbers
  simp only [rowTotalArgs, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval, budgetData,
    budgetSlack, TensorMap.eval, selectTensors, Tuple.get]
  simp only [same.weight, same.rate, capMap_eval, coordinateMap_eval, weightMap_eval,
    same.cap, same.coordinate, same.freeWeight, rowCap, Tuple.append, Adjoint.totalArguments,
    zeroFlags_eval, zeroCaps_eval, flagRow, capRow]

private theorem rowPinArgs_eval (b : BudgetLayout P k) (w : Tensor P)
    (d : ExtendedCertificateData k) (j : Fin k) (r : AdjointDefectEntry k)
    (same : BudgetMatches b w d j r) (ε : ℝ) :
    (rowPinArgs b j).eval (.cons w (.cons (fun _ => ε) .nil)) = pinArgs r.pinCoef r.pinCoefNorm ε := by
  simp only [rowPinArgs, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval, budgetData, budgetSlack,
    TensorMap.eval, selectTensors, Tuple.get, same.pinCoef, capMap_eval, same.cap, rowCap]
  rfl

private theorem coordinateMargin_eval (a b : Fin k → ℝ) (ε : ℝ) (i : Fin k) :
    ((coordinateMargin k).eval (.cons (fun u => a (u 0)) (.cons (fun u => b (u 0))
      (.cons (fun _ => ε) .nil)))).get .here (vecCoord i) = a i-b i+ε := by
  change (∑ u : Coord [k], ∑ v : Coord [k], ∑ _ : Coord [],
    (a (u 0)-b (v 0)+ε)*coordGate i (u 0)*coordGate i (v 0)) = _
  simp_rw [sumVector]
  change (∑ u : Fin k, ∑ v : Fin k, ∑ _ : Coord [], (a u-b v+ε)*coordGate i u*coordGate i v) = _
  simp [Coord, coordGate_eq, mul_ite]

private theorem rowCoordinateArgs_eval (b : BudgetLayout P k) (w : Tensor P)
    (d : ExtendedCertificateData k) (j : Fin k) (r : AdjointDefectEntry k)
    (same : BudgetMatches b w d j r) (ε : ℝ) :
    (rowCoordinateArgs b j).eval (.cons w (.cons (fun _ => ε) .nil)) =
      .cons (fun u => r.coordBound (u 0)) (.cons (fun u => coordRadius d (u 0))
        (.cons (fun _ => ε) .nil)) := by
  simp only [rowCoordinateArgs, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval, budgetData,
    budgetSlack, TensorMap.eval, selectTensors, Tuple.get, same.coordRadius, coordinateMap_eval,
    same.coordinate]
  rfl

attribute [local irreducible] rowTotalArgs rowPinArgs rowCoordinateArgs
attribute [local irreducible] Adjoint.total freeBudget pinBudget coordinateMargin

/-- The finite scalar region verifies the total, both coefficient budgets,
and the exact parameter-domain coordinate radii. -/
theorem rowBudgets_of_checks (b : BudgetLayout P k) (w : Tensor P)
    (d : ExtendedCertificateData k) (j : Fin k) (r : AdjointDefectEntry k)
    (same : BudgetMatches b w d j r)
    (pass : ∀ ε > 0, (rowBudgets b j).Mem w (.cons (fun _ => ε) .nil)) :
    (∀ ε > 0, allPositive [[k],[],[]] ((freeBudget k).eval
      (freeArgs r.freeWeight (AdjointDefectScalars.dualBound b.scalars w j) r.freeDual ε))) ∧
    (∀ ε > 0, allPositive [[],[]] ((pinBudget k).eval (pinArgs r.pinCoef r.pinCoefNorm ε))) ∧
    (∀ ε > 0, allPositive [[]] ((Adjoint.total k).eval (Adjoint.totalArguments d j r ε))) ∧
    (∀ i, coordRadius d i ≤ r.coordBound i) := by
  have checks (ε : ℝ) (hε : 0 < ε) :=
    pass ε hε
  simp only [rowBudgets, Region.inter_mem] at checks
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε hε
    simpa only [AdjointDefectScalars.freeBudgetCheck, Region.Mem, TensorMap.pipeMaps_eval,
      freeBudgetArgs_eval, same.freeWeight, same.cap .freeDual, rowCap] using (checks ε hε).1
  · intro ε hε
    simpa only [Region.Mem, TensorMap.pipeMaps_eval, rowPinArgs_eval b w d j r same] using (checks ε hε).2.1
  · intro ε hε
    simpa only [Region.Mem, TensorMap.pipeMaps_eval, rowTotalArgs_eval b w d j r same] using (checks ε hε).2.2.1
  · intro i
    apply sub_nonneg.mp
    apply (nonnegative_iff_positive_slack _).2
    intro ε hε
    have h := (checks ε hε).2.2.2
    simp only [Region.Mem, TensorMap.pipeMaps_eval, rowCoordinateArgs_eval b w d j r same] at h
    cases eq : (coordinateMargin k).eval
      (.cons (fun u => r.coordBound (u 0)) (.cons (fun u => coordRadius d (u 0))
        (.cons (fun _ => ε) .nil))) with
    | cons v t =>
      cases t
      have hi : 0 < v (vecCoord i) := by rw [eq] at h; exact h.1 (vecCoord i)
      have ev := coordinateMargin_eval r.coordBound (coordRadius d) ε i
      rw [eq] at ev
      exact ev ▸ hi

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
