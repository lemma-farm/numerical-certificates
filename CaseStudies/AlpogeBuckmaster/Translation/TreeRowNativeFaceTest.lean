import Translation.TreeRowNativeFlux

namespace AlpogeBuckmaster.Translation.TreeRowNative

open NumericalCertificates RealNode ComplexNode EnergyLeaf
open Breakdown.CellCert.CellFormula
open TreeCandidate.Program CellReductionCredit
open ComplexNode.CoordinateEvaluation (sum_scalar sum_gate)
noncomputable section

/-- Evaluate a selected checked face test at a physical endpoint. -/
def faceTest (basis : Values P (BasisCoefficients q)) (d : Fin (q+1)) (x : ScalarMap P) :
    ScalarMap P :=
  (basis.pairMaps x).pipeMaps (tensorMap [A,y] =>
    letTensor value : R0 := ∑ᵀ over [A[i,j] as c,y] =>
      c * y ^ (NatExpr.ofInt j) * δ[.integer d.val,i];
    yieldTensors [value])

private theorem faceTest_at (basis : Values P (BasisCoefficients q)) (d : Fin (q+1))
    (x : ScalarMap P) (v : Tensor P) :
    scalarAt (faceTest basis d x) v =
      ∑ j : Fin (q+1), read basis v (pairCoord d j) * scalarAt x v ^ j.val := by
  unfold scalarAt faceTest
  rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, readTuple basis v, scalarAt_eval x v]
  let y := scalarAt x v
  let c := read basis v
  change (∑ u : Coord [q+1,q+1], ∑ _ : Coord [],
    c u * y ^ (u 1).val * (CoordinateEvaluation.gate d (u 0) : ℝ)) = _
  simp only [sum_scalar]
  rw [sumMatrix]
  change (∑ i : Fin (q+1), ∑ j : Fin (q+1),
    c (pairCoord i j) * y ^ j.val * (CoordinateEvaluation.gate d i : ℝ)) = _
  rw [Finset.sum_comm]
  simp only [sum_gate]
  rfl

theorem faceTest_physical (basis : Values P (BasisCoefficients q)) (d : Fin (q+1))
    (x : ScalarMap P) (v : Tensor P) (S : FaceSegment)
    (canonical : S.testCoef = CellCalculusLayout.intervalCoef S.lo S.hi)
    (order : S.lo < S.hi) (checked : CellBasis.Checked (read basis v) 0 S.lo S.hi) :
    scalarAt (faceTest basis d x) v = S.test d (scalarAt x v) := by
  let term (j : ℕ) := S.testCoef d j * scalarAt x v ^ j
  have coeff (j : Fin (q+1)) : read basis v (pairCoord d j) = S.testCoef d j :=
    (basisCoeff_at basis v d j scalarCoord).symm.trans
      (basisCoeff_physical basis v S canonical order checked d j scalarCoord)
  rw [faceTest_at]
  calc
    _ = ∑ j : Fin (q+1), term j :=
      Finset.sum_congr rfl fun j _ => by rw [coeff j]
    _ = ∑ j ∈ Finset.range (q+1), term j := Fin.sum_univ_eq_sum_range term _
    _ = S.test d (scalarAt x v) := by
      change _ = ∑ j ∈ Finset.range (d.val+1), term j
      symm
      apply Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_of_lt d.isLt))
      intro j inTable notAtDegree
      let i : Fin (q+1) := ⟨j, Finset.mem_range.mp inTable⟩
      have h : d < i := by
        have n := not_lt.mp (fun h => notAtDegree (Finset.mem_range.mpr h))
        exact Nat.lt_of_succ_le n
      have zero : S.testCoef d j = 0 := (coeff i).symm.trans (checked.upper d i h)
      simp [term,zero]

end
end AlpogeBuckmaster.Translation.TreeRowNative
