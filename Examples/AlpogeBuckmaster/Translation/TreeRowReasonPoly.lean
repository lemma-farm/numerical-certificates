import Auxiliary.TreeRowReasonPoly
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.TreeRowReason
open NumericalCertificates RealNode Breakdown.CertCell Breakdown.CertCell.Assembly
open Breakdown.CellCert.CellFormula (FaceSegment)
noncomputable section

private def padded (length : ℕ) (row : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < length then row k else 0

private theorem sum_padded (width length : ℕ) (fits : length ≤ width) (row : ℕ → ℝ) (u : ℝ) :
    (∑ k : Fin width, padded length row k.val * u^k.val) =
      ∑ k ∈ Finset.range length, row k * u^k := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => padded length row k * u^k)]
  simp only [padded, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- Encode each truncated coefficient row, padding to one common width with zeros. -/
def polynomialChecks (width targetLength : ℕ) (target : ℕ → ℝ)
    (rowLength : Fin terms → ℕ) (rows : Fin terms → ℕ → ℝ) (scale : Fin terms → ℝ) : Prop :=
  CombinationChecks (fun o => scale (o 0))
    (fun o => padded (rowLength (o 0)) (rows (o 0)) (o 1).val)
    (target := (fun o : Coord [width] => padded targetLength target (o 0).val))

/-- Exact coefficient agreement recovers the identity at every real argument. -/
theorem polynomialIdentity_of_checks (width targetLength : ℕ) (target : ℕ → ℝ)
    (rowLength : Fin terms → ℕ) (rows : Fin terms → ℕ → ℝ) (scale : Fin terms → ℝ)
    (targetFits : targetLength ≤ width) (rowsFit : ∀ i, rowLength i ≤ width)
    (checks : polynomialChecks width targetLength target rowLength rows scale) (u : ℝ) :
    (∑ k ∈ Finset.range targetLength, target k * u^k) =
      ∑ i : Fin terms, scale i * ∑ k ∈ Finset.range (rowLength i), rows i k * u^k := by
  have coeff (k : Fin width) : padded targetLength target k.val =
      ∑ i : Fin terms, scale i * padded (rowLength i) (rows i) k.val :=
    CombinationChecks.coeff_eq checks k
  rw [← sum_padded width targetLength targetFits]
  simp_rw [coeff, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, sum_padded width (rowLength i) (rowsFit i)]

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D} {T : TreeEntry D R}

/-- Coefficient checks for the exact face test and every tile test in a split row. -/
def SplitPolyChecks (rad : Bool) (level lo hi : ℝ) (t : ℕ → ℕ → ℝ) (degree : ℕ)
    (w : SplitChoice T) : Prop :=
  ∀ j : Fin w.tiles, polynomialChecks (max degree w.tdeg + 1) (degree + 1)
    ((keySeg rad level lo hi t).testCoef degree) (fun i : Fin (w.tdeg + 1) => i.val + 1)
    (fun i => (RowEntry.tileSeg rad level w j).testCoef i.val) (fun i => w.coef j i.val)

theorem split_test_of_checks {rad : Bool} {level lo hi : ℝ} {t : ℕ → ℕ → ℝ} {degree : ℕ}
    {w : SplitChoice T} (checks : SplitPolyChecks rad level lo hi t degree w)
    (j : Fin w.tiles) (u : ℝ) :
    (keySeg rad level lo hi t).test degree u =
      ∑ i ∈ Finset.range (w.tdeg + 1), w.coef j i * (RowEntry.tileSeg rad level w j).test i u := by
  have targetFits : degree + 1 ≤ max degree w.tdeg + 1 := Nat.succ_le_succ (le_max_left _ _)
  have rowsFit (i : Fin (w.tdeg + 1)) : i.val + 1 ≤ max degree w.tdeg + 1 :=
    i.isLt.trans_le (Nat.succ_le_succ (le_max_right _ _))
  have poly := polynomialIdentity_of_checks _ _ _ _ _ _ targetFits rowsFit (checks j) u
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => w.coef j i *
    ∑ k ∈ Finset.range (i+1), (RowEntry.tileSeg rad level w j).testCoef i k * u^k)] at poly
  exact poly

private def normalLength (degree : ℕ) (radial : Bool) : ℕ :=
  if radial then degree else degree + 1

private def normalCoeff (S : FaceSegment) (degree : ℕ) (radial : Bool) (k : ℕ) : ℝ :=
  if radial then ((k+1 : ℕ) : ℝ) * S.testCoef degree (k+1) else (k : ℝ) * S.testCoef degree k

private theorem faceDerivative (S : FaceSegment) (degree : ℕ) (u : ℝ) :
    (∑ j ∈ Finset.range (degree+1), (j : ℝ) * S.testCoef degree j * u ^ (j-1)) =
      ∑ k ∈ Finset.range degree, ((k+1 : ℕ) : ℝ) * S.testCoef degree (k+1) * u^k := by
  rw [Finset.sum_range_succ']
  simp

private theorem u_mul_faceDerivative (S : FaceSegment) (degree : ℕ) (u : ℝ) :
    u * (∑ j ∈ Finset.range (degree+1), (j : ℝ) * S.testCoef degree j * u ^ (j-1)) =
      ∑ k ∈ Finset.range (degree+1), (k : ℝ) * S.testCoef degree k * u^k := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases k with
  | zero => simp
  | succ k => rw [Nat.succ_sub_one, pow_succ]; ring

/-- The radial face needs the derivative, and the height face needs the radius times its derivative. -/
def NormalPolyChecks (S : FaceSegment) (degree pdeg : ℕ) (pcoef : ℕ → ℝ) (radial : Bool) : Prop :=
  polynomialChecks (max (degree+1) (pdeg+1)) (normalLength degree radial) (normalCoeff S degree radial)
    (fun i : Fin (pdeg+1) => i.val+1) (fun i => S.testCoef i.val) (fun i => pcoef i.val)

theorem normal_test_of_checks {S : FaceSegment} {degree pdeg : ℕ} {pcoef : ℕ → ℝ} {radial : Bool}
    (checks : NormalPolyChecks S degree pdeg pcoef radial) (u : ℝ) :
    (if radial then
      ∑ j ∈ Finset.range (degree+1), (j : ℝ) * S.testCoef degree j * u ^ (j-1)
    else u * ∑ j ∈ Finset.range (degree+1), (j : ℝ) * S.testCoef degree j * u ^ (j-1)) =
      ∑ i ∈ Finset.range (pdeg+1), pcoef i * S.test i u := by
  have length_le : normalLength degree radial ≤ degree+1 := by cases radial <;> simp [normalLength]
  have targetFits : normalLength degree radial ≤ max (degree+1) (pdeg+1) := length_le.trans (le_max_left _ _)
  have rowsFit (i : Fin (pdeg+1)) : i.val+1 ≤ max (degree+1) (pdeg+1) := i.isLt.trans_le (le_max_right _ _)
  have poly := polynomialIdentity_of_checks _ _ _ _ _ _ targetFits rowsFit checks u
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => pcoef i *
    ∑ k ∈ Finset.range (i+1), S.testCoef i k * u^k)] at poly
  cases radial with
  | false =>
    change u * (∑ j ∈ Finset.range (degree+1), (j : ℝ) * S.testCoef degree j * u ^ (j-1)) = _
    rw [u_mul_faceDerivative]
    simpa only [normalLength, normalCoeff, Bool.false_eq_true, ite_false, FaceSegment.test] using poly
  | true =>
    change (∑ j ∈ Finset.range (degree+1), (j : ℝ) * S.testCoef degree j * u ^ (j-1)) = _
    rw [faceDerivative]
    simpa only [normalLength, normalCoeff, ite_true, FaceSegment.test] using poly

end
end AlpogeBuckmaster.Translation.TreeRowReason
