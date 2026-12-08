import Certificate.CertificateScalarsLocal
import Auxiliary.OffsetParameters
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.CertificateScalars

open NumericalCertificates RealNode Breakdown
open private flag from Auxiliary.ParameterDomain
noncomputable section

private def scalar (x : ℝ) : Tensor R0 := fun _ => x

private theorem scalar_forall (P : Prop) : (∀ _ : Coord [], P) ↔ P :=
  ⟨fun h => h (fun i => Fin.elim0 i), fun h _ => h⟩

def defectSizeArgsFor (d : ExtendedCertificateData k) (q gap : Fin k → ℝ) (ε : ℝ) :
    Tuple Tensor [R0, R0, R0, Vec k, R0, R0, R0, R0, R0, R0] :=
  .cons (scalar (d.defectBound q)) (.cons (scalar (d.defectRowBound q)) (.cons (scalar d.defectMax)
    (.cons (fun o => gap (o 0)) (.cons (scalar d.coerciveL2) (.cons (scalar d.coercivePin)
    (.cons (scalar d.rowBound) (.cons (scalar d.gapSize) (.cons (scalar d.sizeBound)
    (.cons (scalar ε) .nil)))))))))

def defectSizeArgs (d : ExtendedCertificateData k) (q : Fin k → ℝ) (ε : ℝ) :
    Tuple Tensor [R0, R0, R0, Vec k, R0, R0, R0, R0, R0, R0] :=
  defectSizeArgsFor d q (d.targetGap q) ε

private theorem defectSize_eval (d : ExtendedCertificateData k) (q : Fin k → ℝ) (ε : ℝ) :
    (defectSize k).eval (defectSizeArgs d q ε) =
      .cons (scalar (d.defectBound q + ε)) (.cons (scalar (d.defectRowBound q + ε))
        (.cons (scalar (d.defectMax - d.defectBound q + ε)) (.cons (scalar
          ((1 - d.transferLoss) * d.sizeBound -
            (d.coerciveL2 * d.defectBound q + d.defectRowBound q + d.coercivePin * vecNorm (d.targetGap q)) + ε))
          .nil))) := by
  let sq := ∑ u : Coord [k], (d.targetGap q (u 0)) ^ 2
  change Tuple.cons (scalar (∑ _ : Coord [], ∑ _ : Coord [], (d.defectBound q + ε)))
    (.cons (scalar (∑ _ : Coord [], ∑ _ : Coord [], (d.defectRowBound q + ε)))
      (.cons (scalar (∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
        (d.defectMax - d.defectBound q + ε)))
      (.cons (scalar (∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
        ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
        ((1 - (d.coerciveL2 + d.rowBound) * d.gapSize) * d.sizeBound -
          (d.coerciveL2 * d.defectBound q + d.defectRowBound q + d.coercivePin * Real.sqrt sq) + ε))) .nil))) = _
  have norm_eq : Real.sqrt sq = vecNorm (d.targetGap q) := by
    unfold sq vecNorm
    rw [sumVector]
    rfl
  simp [Coord, norm_eq, ExtendedCertificateData.transferLoss]

/-- The pointwise defect and size inequalities are equivalent to the four
residual tests at all positive slack values. -/
theorem defectSize_iff (d : ExtendedCertificateData k) (q : Fin k → ℝ) :
    (∀ ε : ℝ, 0 < ε → allPositive [[], [], [], []] ((defectSize k).eval (defectSizeArgs d q ε))) ↔
      (0 ≤ d.defectBound q ∧ 0 ≤ d.defectRowBound q) ∧ d.defectBound q ≤ d.defectMax ∧
      d.coerciveL2 * d.defectBound q + d.defectRowBound q + d.coercivePin * vecNorm (d.targetGap q)
        ≤ (1 - d.transferLoss) * d.sizeBound := by
  simp only [defectSize_eval, allPositive, scalar, scalar_forall, and_true, imp_and, forall_and]
  rw [← sub_nonneg (a := d.defectMax), ← sub_nonneg (a := (1 - d.transferLoss) * d.sizeBound)]
  simp only [← nonnegative_iff_positive_slack, and_assoc]

def adjointSignsArgs (d : ExtendedCertificateData k) (j : Fin k) (ε : ℝ) :
    Tuple Tensor [R0, R0, R0, R0] :=
  .cons (scalar (d.adjointL2 j)) (.cons (scalar (d.adjointDefect j))
    (.cons (scalar (d.adjointQuad j)) (.cons (scalar ε) .nil)))

private theorem adjointSigns_eval (d : ExtendedCertificateData k) (j : Fin k) (ε : ℝ) :
    adjointSigns.eval (adjointSignsArgs d j ε) =
      .cons (scalar (d.adjointL2 j + ε)) (.cons (scalar (d.adjointDefect j + ε))
        (.cons (scalar (d.adjointQuad j + ε)) .nil)) := by
  change Tuple.cons (scalar (∑ _ : Coord [], ∑ _ : Coord [], (d.adjointL2 j + ε)))
    (.cons (scalar (∑ _ : Coord [], ∑ _ : Coord [], (d.adjointDefect j + ε)))
      (.cons (scalar (∑ _ : Coord [], ∑ _ : Coord [], (d.adjointQuad j + ε))) .nil)) = _
  simp [Coord]

theorem adjointSigns_iff (d : ExtendedCertificateData k) (j : Fin k) :
    (∀ ε : ℝ, 0 < ε → allPositive [[], [], []] (adjointSigns.eval (adjointSignsArgs d j ε))) ↔
      0 ≤ d.adjointL2 j ∧ 0 ≤ d.adjointDefect j ∧ 0 ≤ d.adjointQuad j := by
  simp only [adjointSigns_eval, allPositive, scalar, scalar_forall, and_true, imp_and, forall_and,
    ← nonnegative_iff_positive_slack]

def adjointInclusionArgsFor (d : ExtendedCertificateData k) (j : Fin k) (error : Fin k → ℝ) (ε : ℝ) :
    Tuple Tensor [Vec k, R0, R0, R0, R0, R0, R0, R0, R0] :=
  .cons (fun o => error (o 0)) (.cons (scalar (d.adjointQuad j))
    (.cons (scalar (d.adjointDefect j)) (.cons (scalar (d.adjointOffset j))
    (.cons (scalar (d.scale j)) (.cons (scalar (d.radius j)) (.cons (scalar d.sizeBound)
    (.cons (scalar d.multiplierWeight) (.cons (scalar ε) .nil))))))))

private theorem adjointInclusion_eval (d : ExtendedCertificateData k) (j : Fin k) (error : Fin k → ℝ) (ε : ℝ) :
    (adjointInclusion k).eval (adjointInclusionArgsFor d j error ε) =
      .cons (scalar (|d.scale j| * d.radius j -
        (d.adjointQuad j * (2 * d.sizeBound)^2 + 2 * d.sizeBound * Real.sqrt (d.adjointDefect j ^ 2
          + (vecNorm error / d.multiplierWeight)^2) + d.adjointOffset j) + ε)) .nil := by
  let sq := ∑ u : Coord [k], (error (u 0))^2
  change Tuple.cons (scalar (∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    (Real.sqrt ((d.scale j)^2) * d.radius j -
      (d.adjointQuad j * (2 * d.sizeBound)^2 + 2 * d.sizeBound * Real.sqrt (d.adjointDefect j ^ 2
        + (Real.sqrt sq / d.multiplierWeight)^2) + d.adjointOffset j) + ε))) .nil = _
  have norm_eq : Real.sqrt sq = vecNorm error := by
    unfold sq vecNorm
    rw [sumVector]
    rfl
  simp [Coord, norm_eq, Real.sqrt_sq_eq_abs]

theorem adjointInclusionFor_iff (d : ExtendedCertificateData k) (j : Fin k) (error : Fin k → ℝ) :
    (∀ ε : ℝ, 0 < ε → allPositive [[]] ((adjointInclusion k).eval (adjointInclusionArgsFor d j error ε))) ↔
      d.adjointQuad j * (2 * d.sizeBound)^2 + 2 * d.sizeBound * Real.sqrt (d.adjointDefect j ^ 2
        + (vecNorm error / d.multiplierWeight)^2) + d.adjointOffset j ≤
          |d.scale j| * d.radius j := by
  simp only [adjointInclusion_eval, allPositive, scalar, scalar_forall, and_true,
    ← nonnegative_iff_positive_slack, sub_nonneg]

def adjointInclusionArgs (d : ExtendedCertificateData k) (q : Fin k → ℝ) (j : Fin k) (ε : ℝ) :
    Tuple Tensor [Vec k, R0, R0, R0, R0, R0, R0, R0, R0] :=
  adjointInclusionArgsFor d j (d.actuatorAdjointError q j) ε

theorem adjointInclusion_iff (d : ExtendedCertificateData k) (q : Fin k → ℝ) (j : Fin k) :
    (∀ ε : ℝ, 0 < ε → allPositive [[]] ((adjointInclusion k).eval (adjointInclusionArgs d q j ε))) ↔
      d.adjointQuad j * (2 * d.sizeBound)^2 + 2 * d.sizeBound * Real.sqrt (d.adjointDefect j ^ 2
        + (vecNorm (d.actuatorAdjointError q j) / d.multiplierWeight)^2) + d.adjointOffset j ≤
          |d.scale j| * d.radius j :=
  adjointInclusionFor_iff d j (d.actuatorAdjointError q j)

/-- Evaluate the existing stiff-offset residual on the same multiplier, frame
and coordinate scales as the paper's pointwise test. -/
def stiffOffsetAt (d : ExtendedCertificateData k) (q : Fin k → ℝ) (ε : ℝ) : Tuple Tensor [R0] :=
  (Parameters.stiffOffset k).eval (Parameters.stiffOffsetArguments (fun u => flag d.adjointSet (u 0))
    (fun u => d.frame (u 0) (u 1)) (d.multiplier q) d.scale q d.stiffOffset ε)

private theorem stiffOffsetAt_eval (d : ExtendedCertificateData k) (q : Fin k → ℝ) (ε : ℝ) (o : Coord []) :
    (stiffOffsetAt d q ε).get .here o = d.stiffOffset -
      Real.sqrt (∑ j ∈ d.adjointSetᶜ, (∑ i, d.frame i j * d.multiplier q i - d.scale j * q j)^2) + ε := by
  unfold stiffOffsetAt
  rw [Parameters.stiffOffset_eval, Parameters.adjointSet_flag]
  rfl

private theorem scalar_positive_iff (v : Tuple Tensor [R0]) :
    allPositive [[]] v ↔ ∀ o, 0 < v.get .here o := by
  cases v with | cons _ _ => simp [allPositive, Tuple.get]

theorem stiffOffsetAt_iff (d : ExtendedCertificateData k) (q : Fin k → ℝ) :
    (∀ ε : ℝ, 0 < ε → allPositive [[]] (stiffOffsetAt d q ε)) ↔
      Real.sqrt (∑ j ∈ d.adjointSetᶜ, (∑ i, d.frame i j * d.multiplier q i - d.scale j * q j)^2) ≤ d.stiffOffset := by
  simp only [scalar_positive_iff, stiffOffsetAt_eval, scalar_forall,
    ← nonnegative_iff_positive_slack, sub_nonneg]

/-- Arithmetic checks at every parameter in the paper domain and every active adjoint. -/
structure ParameterChecks (d : ExtendedCertificateData k) : Prop where
  defectSize : ∀ q ∈ d.params, ∀ ε : ℝ, 0 < ε →
    allPositive [[], [], [], []] ((CertificateScalars.defectSize k).eval (defectSizeArgs d q ε))
  adjointSigns : ∀ j ∈ d.adjointSet, ∀ ε : ℝ, 0 < ε →
    allPositive [[], [], []] (CertificateScalars.adjointSigns.eval (adjointSignsArgs d j ε))
  adjointInclusion : ∀ j ∈ d.adjointSet, ∀ q ∈ d.params, ∀ ε : ℝ, 0 < ε →
    allPositive [[]] ((CertificateScalars.adjointInclusion k).eval (adjointInclusionArgs d q j ε))
  stiffOffset : ∀ q ∈ d.params, ∀ ε : ℝ, 0 < ε → allPositive [[]] (stiffOffsetAt d q ε)

/-- The parameter-dependent arithmetic fields of the paper's `CertificateClauses`. -/
structure ParameterClauses (d : ExtendedCertificateData k) : Prop where
  defect_nonneg : ∀ q ∈ d.params, 0 ≤ d.defectBound q ∧ 0 ≤ d.defectRowBound q
  defect_le : ∀ q ∈ d.params, d.defectBound q ≤ d.defectMax
  size : ∀ q ∈ d.params, d.coerciveL2 * d.defectBound q + d.defectRowBound q
    + d.coercivePin * vecNorm (d.targetGap q) ≤ (1 - d.transferLoss) * d.sizeBound
  adjointL2_nonneg : ∀ j ∈ d.adjointSet, 0 ≤ d.adjointL2 j
  adjointDefect_nonneg : ∀ j ∈ d.adjointSet, 0 ≤ d.adjointDefect j
  adjointQuad_nonneg : ∀ j ∈ d.adjointSet, 0 ≤ d.adjointQuad j
  adjoint_inclusion : ∀ j ∈ d.adjointSet, ∀ q ∈ d.params,
    d.adjointQuad j * (2 * d.sizeBound)^2 + 2 * d.sizeBound * Real.sqrt (d.adjointDefect j ^ 2
      + (vecNorm (d.actuatorAdjointError q j) / d.multiplierWeight)^2) + d.adjointOffset j ≤
      |d.scale j| * d.radius j
  stiff_offset : ∀ q ∈ d.params, Real.sqrt (∑ j ∈ d.adjointSetᶜ,
    (∑ i, d.frame i j * d.multiplier q i - d.scale j * q j)^2) ≤ d.stiffOffset

theorem parameterClauses_of_checks {d : ExtendedCertificateData k}
    (checks : ParameterChecks d) : ParameterClauses d := by
  have defect q hq := (defectSize_iff d q).mp (checks.defectSize q hq)
  have signs j hj := (adjointSigns_iff d j).mp (checks.adjointSigns j hj)
  exact
    { defect_nonneg := fun q hq => (defect q hq).1
      defect_le := fun q hq => (defect q hq).2.1
      size := fun q hq => (defect q hq).2.2
      adjointL2_nonneg := fun j hj => (signs j hj).1
      adjointDefect_nonneg := fun j hj => (signs j hj).2.1
      adjointQuad_nonneg := fun j hj => (signs j hj).2.2
      adjoint_inclusion := fun j hj q hq => (adjointInclusion_iff d q j).mp (checks.adjointInclusion j hj q hq)
      stiff_offset := fun q hq => (stiffOffsetAt_iff d q).mp (checks.stiffOffset q hq) }

end
end AlpogeBuckmaster.Translation.CertificateScalars
