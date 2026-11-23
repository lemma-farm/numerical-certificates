import Auxiliary.CreditPatchTrace
import Translation.CreditPatch

namespace AlpogeBuckmaster.Translation.CreditPatch
open NumericalCertificates RealNode Breakdown.CertCell
noncomputable section

def evalRow (A : Tensor (Mat rows terms)) (i : Fin rows) (r : ℝ) : ℝ :=
  ∑ k : Fin terms, A (pairCoord i k) * r^k.val

private theorem shiftedPolynomial (B : Tensor (Mat tests degree)) (i : Fin tests) (r : ℝ) :
    (∑ e : Fin (degree+1), shiftedCoeff B i e * r^e.val) = r * evalRow B i r := by
  unfold shiftedCoeff evalRow
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have select : (∑ e : Fin (degree+1), (if e = k.succ then B (pairCoord i k) else 0) * r^e.val) =
      B (pairCoord i k) * r^(k.succ).val := by simp [ite_mul]
  rw [select, Fin.val_succ, pow_succ]
  ring

private theorem expandedPolynomial (L : Tensor (Mat tests data)) (owner : Tensor (Flags data))
    (S : Tensor (Mat data (degree+1))) (s : ℤ) (i : Fin tests) (r : ℝ) :
    (∑ e : Fin (degree+1), expandedCoeff L owner S s i e * r^e.val) =
      ∑ d : Fin data, if owner (vecCoord d) = s then L (pairCoord i d) * evalRow S d r else 0 := by
  unfold expandedCoeff evalRow
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : owner (vecCoord d) = s <;> simp [h, Finset.mul_sum, mul_assoc]

private def segmentIds (P : Bridge.CreditPatch) : Tensor (Flags P.dataCount) :=
  fun o => (P.dataOf (o 0)).1.val

/-- Check the coefficient identities for the test trace on each segment. -/
def TraceChecks (P : Bridge.CreditPatch) (L : Tensor (Mat P.testCount P.dataCount))
    (B : Fin P.segmentCount → Tensor (Mat P.testCount degree))
    (S : Tensor (Mat P.dataCount (degree+1))) : Prop :=
  ∀ (s : Fin P.segmentCount) (ε : ℝ), 0 < ε → ∀ (i : Fin P.testCount) (e : Fin (degree+1)),
    0 < ((traceResiduals P.testCount P.dataCount degree s.val).eval
      (.cons L (.cons (segmentIds P) (.cons (B s) (.cons S (.cons (fun _ => ε) .nil)))))).get .here (pairCoord i e)

/-- Recover the paper trace expansion on the full segment from its polynomial coefficients. -/
theorem traceExpansion_of_checks (P : Bridge.CreditPatch) (L : Tensor (Mat P.testCount P.dataCount))
    (B : Fin P.segmentCount → Tensor (Mat P.testCount degree)) (S : Tensor (Mat P.dataCount (degree+1)))
    (trace : ∀ i d, L (pairCoord i d) = P.traceMap i d)
    (bottom : ∀ i s r, (P.segment s).lower ≤ r → r ≤ (P.segment s).upper →
      P.test i (r,0) = evalRow (B s) i r)
    (side : ∀ d r, (P.segment (P.dataOf d).1).lower ≤ r → r ≤ (P.segment (P.dataOf d).1).upper →
      (P.segment (P.dataOf d).1).test (P.dataOf d).2 r = evalRow S d r)
    (checks : TraceChecks P L B S) :
    ∀ i s r, (P.segment s).lower ≤ r → r ≤ (P.segment s).upper →
      r * P.test i (r,0) = ∑ d, if (P.dataOf d).1 = s then
        P.traceMap i d * (P.segment (P.dataOf d).1).test (P.dataOf d).2 r else 0 := by
  intro i s r lo hi
  have coeff (e : Fin (degree+1)) :
      shiftedCoeff (B s) i e = expandedCoeff L (segmentIds P) S s.val i e := by
    by_contra diff
    let ε := |shiftedCoeff (B s) i e - expandedCoeff L (segmentIds P) S s.val i e|
    have pass := checks s ε (abs_pos.mpr (sub_ne_zero.mpr diff)) i e
    rw [traceResiduals_eval] at pass
    simp [ε] at pass
  rw [bottom i s r lo hi, ← shiftedPolynomial]
  simp_rw [coeff]
  rw [expandedPolynomial]
  apply Finset.sum_congr rfl
  intro d _
  have id : segmentIds P (vecCoord d) = (s.val : ℤ) ↔ (P.dataOf d).1 = s := by
    simp [segmentIds, vecCoord, Fin.ext_iff.symm]
  by_cases h : (P.dataOf d).1 = s
  · have sideAt := side d r (by simpa only [h] using lo) (by simpa only [h] using hi)
    simp [id, h, trace, sideAt]
  · simp [id, h]

open ComplexNode (CMat) in
/-- Certify the algebraic credit fields with one trace table in both checks. -/
theorem algebraAndTrace_of_checks (P : Bridge.CreditPatch) (A I : Tensor (Mat P.testCount P.testCount))
    (L : Tensor (Mat P.testCount P.dataCount)) (C : Tensor (CMat P.dataCount P.dataCount))
    (B : Fin P.segmentCount → Tensor (Mat P.testCount degree)) (S : Tensor (Mat P.dataCount (degree+1)))
    (bottom : ∀ i s r, (P.segment s).lower ≤ r → r ≤ (P.segment s).upper →
      P.test i (r,0) = evalRow (B s) i r)
    (side : ∀ d r, (P.segment (P.dataOf d).1).lower ≤ r → r ≤ (P.segment (P.dataOf d).1).upper →
      (P.segment (P.dataOf d).1).test (P.dataOf d).2 r = evalRow S d r)
    (formChecks : TestFormChecks A I) (creditChecks : DominanceChecks I L C) (traceChecks : TraceChecks P L B S) :
    let Q := withAlgebraTables P A L C
    Q.testForm.PosDef ∧ (∀ g : Fin Q.dataCount → ℂ,
      Coupling.quadForm Q.credit g ≤ Coupling.realQuadForm Q.testForm⁻¹ (Q.traceData g)) ∧
    ∀ i s r, (Q.segment s).lower ≤ r → r ≤ (Q.segment s).upper →
      r * Q.test i (r,0) = ∑ d, if (Q.dataOf d).1 = s then
        Q.traceMap i d * (Q.segment (Q.dataOf d).1).test (Q.dataOf d).2 r else 0 := by
  let Q := withAlgebraTables P A L C
  obtain ⟨pos, credit⟩ := algebra_of_checks P A I L C formChecks creditChecks
  exact ⟨pos, credit, traceExpansion_of_checks Q L B S (fun _ _ => rfl) bottom side traceChecks⟩

end
end AlpogeBuckmaster.Translation.CreditPatch
