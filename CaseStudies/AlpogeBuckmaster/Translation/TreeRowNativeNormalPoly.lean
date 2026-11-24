import Translation.TreeRowNativeNormalFace
import Translation.TreeGaugeStack
import Translation.TreeRowReasonPoly

namespace AlpogeBuckmaster.Translation.TreeRowNative

open NumericalCertificates RealNode EnergyLeaf Breakdown.CertCell
open Breakdown.CellCert.CellFormula Breakdown.CellCert.CellAnalysis
open TreeCandidate.Program CellReductionCredit TreeGaugePhysical TreeRowReason
open ComplexNode.CoordinateEvaluation (sum_scalar)
open private normalLength normalCoeff padded from Translation.TreeRowReasonPoly
noncomputable section

private def scaledCoefficient (basis : Values P (BasisCoefficients q)) (row col : Fin (q+1)) :
    ScalarMap P :=
  (basisCoeff basis row col).pipeMaps (tensorMap [x] =>
    letTensor out : R0 := ∑ᵀ over [x] => x * Expr.toReal (.integer col.val);
    yieldTensors [out])

private theorem scaledCoefficient_at (basis : Values P (BasisCoefficients q)) (row col : Fin (q+1))
    (v : Tensor P) : scalarAt (scaledCoefficient basis row col) v =
      (col.val : ℝ) * read basis v (pairCoord row col) := by
  unfold scalarAt scaledCoefficient
  rw [TensorMap.pipeMaps_eval, readTuple]
  change (∑ o : Coord [], read (basisCoeff basis row col) v o * (col.val : ℝ)) = _
  simp_rw [basisCoeff_at]
  rw [sum_scalar]
  exact mul_comm _ _

private def normalTarget (basis : Values P (BasisCoefficients q)) (degree pdeg : Fin (q+1))
    (radial : Bool) : Values P (Vec (max (degree.val+1) (pdeg.val+1))) :=
  stackScalars fun j =>
    let col := if radial then j.val+1 else j.val
    if h : col ≤ degree.val then scaledCoefficient basis degree ⟨col, h.trans_lt degree.isLt⟩
    else constant 0

private def normalMoments (basis : Values P (BasisCoefficients q)) (degree pdeg : Fin (q+1)) :
    Values P (Mat (pdeg.val+1) (max (degree.val+1) (pdeg.val+1))) :=
  stackRows fun i => stackScalars fun j =>
    let row : Fin (q+1) := ⟨i.val,i.isLt.trans_le (Nat.succ_le_of_lt pdeg.isLt)⟩
    if h : j.val ≤ i.val then basisCoeff basis row ⟨j.val,h.trans_lt row.isLt⟩ else constant 0

/-- Compare the physical normal derivative test against the same face moments used in the recurrence. -/
def normalPolynomialRegion (basis : Values P (BasisCoefficients q)) (degree pdeg : Fin (q+1))
    (coef : Values P (Vec (pdeg.val+1))) (radial : Bool) : Region P (Tests width) :=
  polynomialRegion coef (normalMoments basis degree pdeg) (normalTarget basis degree pdeg radial)

theorem normalPolynomial_of_passes (basis : Values P (BasisCoefficients q))
    (degree pdeg : Fin (q+1)) (coef : Values P (Vec (pdeg.val+1))) (radial : Bool)
    (v : Tensor P) (S : FaceSegment) (canonical : S.testCoef = CellCalculusLayout.intervalCoef S.lo S.hi)
    (order : S.lo < S.hi) (checked : CellBasis.Checked (read basis v) 0 S.lo S.hi)
    (pass : ∀ ε > 0,
      (normalPolynomialRegion (width := width) basis degree pdeg coef radial).Mem v (tests (fun _ => 0) ε)) :
    NormalPolyChecks S degree pdeg (extend (fun i => read coef v (vecCoord i))) radial := by
  let width := max (degree.val+1) (pdeg.val+1)
  have table (i j : Fin (q+1)) : read basis v (pairCoord i j) = S.testCoef i j :=
    (basisCoeff_at basis v i j scalarCoord).symm.trans
      (basisCoeff_physical basis v S canonical order checked i j scalarCoord)
  have target (j : Fin width) :
      read (normalTarget basis degree pdeg radial) v (vecCoord j) =
        padded (normalLength degree radial) (normalCoeff S degree radial) j := by
    rw [normalTarget, stackScalars_read]
    cases radial
    · simp only [Bool.false_eq_true, ite_false]
      by_cases h : j.val ≤ degree.val
      · rw [dite_eq_left h]
        change scalarAt (scaledCoefficient basis degree _) v = _
        rw [scaledCoefficient_at, table]
        simp [padded, normalLength, normalCoeff, Nat.lt_succ_iff.mpr h]
      · rw [dite_eq_right h]
        change scalarAt (constant 0) v = _
        rw [constant_eval]
        simp [padded, normalLength, h]
    · simp only [ite_true]
      by_cases h : j.val+1 ≤ degree.val
      · rw [dite_eq_left h]
        change scalarAt (scaledCoefficient basis degree _) v = _
        rw [scaledCoefficient_at, table]
        simp [padded, normalLength, normalCoeff, Nat.lt_of_succ_le h, Nat.cast_add]
      · rw [dite_eq_right h]
        change scalarAt (constant 0) v = _
        rw [constant_eval]
        simp [padded, normalLength, show ¬ j.val < degree.val from fun a => h (Nat.succ_le_of_lt a)]
  have moments (i : Fin (pdeg.val+1)) (j : Fin width) :
      read (normalMoments basis degree pdeg) v (pairCoord i j) = padded (i.val+1) (S.testCoef i.val) j := by
    rw [normalMoments, stackRows_read, stackScalars_read]
    by_cases h : j.val ≤ i.val
    · rw [dite_eq_left h, basisCoeff_at,table]
      simp [padded, Nat.lt_succ_iff.mpr h]
    · rw [dite_eq_right h]
      change scalarAt (constant 0) v = _
      rw [constant_eval]
      simp [padded, h]
  have h := polynomialRegion_sound coef (normalMoments basis degree pdeg)
    (normalTarget basis degree pdeg radial) v pass
  have scalars : read coef v =
      (fun o : Coord [pdeg.val+1] => extend (fun i => read coef v (vecCoord i)) (o 0).val) := by
    funext o
    change Coord [pdeg.val+1] at o
    have hj : (o 0).val < pdeg.val+1 := (o 0).isLt
    rw [extend, dite_eq_left hj]
    congr
    funext j
    fin_cases j
    rfl
  have rows : read (normalMoments basis degree pdeg) v =
      (fun o : Coord [pdeg.val+1,width] => padded ((o 0).val+1) (S.testCoef (o 0).val) (o 1)) := by
    funext o
    have eq : pairCoord (o 0) (o 1) = o := by
      funext j
      fin_cases j <;> rfl
    exact eq ▸ moments (o 0) (o 1)
  have wanted : read (normalTarget basis degree pdeg radial) v =
      (fun o : Coord [width] => padded (normalLength degree radial) (normalCoeff S degree radial) (o 0)) := by
    funext o
    change Coord [width] at o
    have eq : vecCoord (o 0) = o := by
      funext j
      fin_cases j
      rfl
    exact eq ▸ target (o 0)
  rwa [scalars,rows,wanted] at h

end
end AlpogeBuckmaster.Translation.TreeRowNative
