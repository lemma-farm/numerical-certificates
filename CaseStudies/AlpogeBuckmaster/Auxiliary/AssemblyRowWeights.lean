import Certificate.AssemblyRowWeights
import Auxiliary.TreeGaugeKernel
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace AlpogeBuckmaster.Translation.AssemblyRows
open NumericalCertificates RealNode Matrix
open ComplexNode (CMat)
open scoped ComplexOrder
noncomputable section

private def gateR (i j : Fin n) : ℝ :=
  ((if (i.val : ℤ) - j.val = 0 then 1 else 0 : ℤ) : ℝ)

private theorem gateR_eq (i j : Fin n) : gateR i j = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [gateR, sub_eq_zero, Fin.ext_iff.symm, h]

private def gate (i j : Fin n) : ℂ := (gateR i j : ℂ)

private theorem gate_eq (i j : Fin n) : gate i j = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [gate, gateR_eq, h]

private def kappaValues (rowCost cellCost : ℝ) : Tensor (Vec 2) :=
  fun o => if (o 0).val = 0 then rowCost else cellCost - rowCost

def ScalarChecks (leak : Tensor (Vec tested)) (strain velocity : Tensor (Vec resolved))
    (rowCost cellCost : ℝ) : Prop :=
  allPositive [[tested], [resolved], [resolved]] (.cons leak (.cons strain (.cons velocity .nil))) ∧
    ∀ ε > 0, allPositive [[2]]
      (slackenedCosts.eval (.cons (kappaValues rowCost cellCost) (.cons (fun _ => ε) .nil)))

private theorem slackenedCosts_at (a : Tensor (Vec 2)) (ε : ℝ) (i : Fin 2) :
    (slackenedCosts.eval (.cons a (.cons (fun _ => ε) .nil))).get .here (vecCoord i) =
      a (vecCoord i) + ε := by
  change (∑ u : Coord [2], ∑ _ : Coord [], (a u + ε) * gateR i (u 0)) = _
  rw [sumVector]
  change (∑ j : Fin 2, ∑ _ : Coord [], (a (vecCoord j) + ε) * gateR i j) = _
  simp [gateR_eq, mul_ite, Coord]

theorem ScalarChecks.sound {leak : Tensor (Vec tested)} {strain velocity : Tensor (Vec resolved)}
    {rowCost cellCost : ℝ} (h : ScalarChecks leak strain velocity rowCost cellCost) :
    (∀ i, 0 < leak (vecCoord i)) ∧ (∀ i, 0 < strain (vecCoord i) ∧ 0 < velocity (vecCoord i)) ∧
      0 ≤ rowCost ∧ rowCost ≤ cellCost := by
  have nonneg (i : Fin 2) : 0 ≤ kappaValues rowCost cellCost (vecCoord i) := by
    apply (nonnegative_iff_positive_slack _).mpr
    intro ε hε
    have pass := (h.2 ε hε).1 (vecCoord i)
    change 0 < (slackenedCosts.eval (.cons (kappaValues rowCost cellCost)
      (.cons (fun _ => ε) .nil))).get .here (vecCoord i) at pass
    rwa [slackenedCosts_at] at pass
  refine ⟨fun i => h.1.1 (vecCoord i),
    fun i => ⟨h.1.2.1 (vecCoord i), h.1.2.2.1 (vecCoord i)⟩, ?_, sub_nonneg.mp ?_⟩
  · simpa [kappaValues, vecCoord] using nonneg 0
  · simpa [kappaValues, vecCoord] using nonneg 1

private def factorGram (f : Tensor (CMat rank rows)) : Tensor (CMat rows rows) := fun o =>
  ∑ u : Coord [rank,rows], ∑ v : Coord [rank,rows],
    star (f u) * f v * gate (o 0) (u 1) * gate (u 0) (v 0) * gate (o 1) (v 1)

private theorem factorGram_at (f : Tensor (CMat rank rows)) (i j : Fin rows) :
    factorGram f (pairCoord i j) = ∑ k : Fin rank, star (f (pairCoord k i)) * f (pairCoord k j) := by
  unfold factorGram
  simp_rw [sumMatrix]
  change (∑ k : Fin rank, ∑ a : Fin rows, ∑ l : Fin rank, ∑ b : Fin rows,
    star (f (pairCoord k a)) * f (pairCoord l b) * gate i a * gate k l * gate j b) = _
  simp [gate_eq, mul_ite]

private def difference (a : Tensor (CMat rows rows)) (f : Tensor (CMat rank rows)) :
    Tensor (CMat rows rows) := ((factorDifference rows rank).eval (.cons a (.cons f .nil))).get .here

private theorem difference_at (a : Tensor (CMat rows rows)) (f : Tensor (CMat rank rows))
    (i j : Fin rows) :
    difference a f (pairCoord i j) =
      a (pairCoord i j) - ∑ k : Fin rank, star (f (pairCoord k i)) * f (pairCoord k j) := by
  change (∑ u : Coord [rows,rows], ∑ v : Coord [rows,rows],
    (a u - factorGram f v) * gate i (u 0) * gate j (u 1) * gate i (v 0) * gate j (v 1)) = _
  simp_rw [sumMatrix]
  change (∑ x : Fin rows, ∑ y : Fin rows, ∑ z : Fin rows, ∑ w : Fin rows,
    (a (pairCoord x y) - factorGram f (pairCoord z w)) *
      gate i x * gate j y * gate i z * gate j w) = _
  simp [gate_eq, mul_ite, factorGram_at]

def FactorChecks (a : Tensor (CMat rows rows)) (f : Tensor (CMat rank rows)) : Prop :=
  ∀ ε > 0, allPositive [[rows, rows]]
    ((factorResidual rows rank).eval (.cons a (.cons f (.cons (fun _ => ε) .nil))))

/-- A supplied factor is checked entrywise, so the input matrix is positive
semidefinite even if its kernel is nontrivial. -/
theorem FactorChecks.posSemidef {a : Tensor (CMat rows rows)} {f : Tensor (CMat rank rows)}
    (h : FactorChecks a f) : (Matrix.of (fun i j => a (pairCoord i j))).PosSemidef := by
  have vanishes : TreeGauge.EntriesVanish (difference a f) := by
    intro ε hε o
    have pass := (h ε hε).1 o
    change 0 < ((factorResidual rows rank).eval (.cons a (.cons f (.cons (fun _ => ε) .nil)))).get .here o at pass
    simp only [factorResidual, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval] at pass
    have append (x : Tuple Tensor [CMat rows rows]) :
        x.append (.cons (fun _ => ε : Tensor R0) .nil) =
          .cons (x.get .here) (.cons (fun _ => ε : Tensor R0) .nil) := by
      cases x with
      | cons z tail => cases tail; rfl
    change 0 < ((TreeGauge.zeroEntries rows rows).eval
      (((factorDifference rows rank).eval (.cons a (.cons f .nil))).append
        (.cons (fun _ => ε : Tensor R0) .nil))).get .here o at pass
    rw [append] at pass
    exact pass
  let F : Matrix (Fin rank) (Fin rows) ℂ := fun i j => f (pairCoord i j)
  have eq : Matrix.of (fun i j => a (pairCoord i j)) = Fᴴ * F := by
    ext i j
    have hz := vanishes.at i j
    rw [difference_at] at hz
    exact sub_eq_zero.mp hz
  rw [eq]
  exact posSemidef_conjTranspose_mul_self F

end
end AlpogeBuckmaster.Translation.AssemblyRows
