import Certificate.DefectRows
import Auxiliary.ActuatorPairing
import Translation.OffsetEnclosure
import Translation.CertificateScalarsData

namespace AlpogeBuckmaster.Translation.DefectRows

open NumericalCertificates RealNode MeasureTheory
open Breakdown Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open scoped NNReal
noncomputable section

private def scalar (x : ℝ) : Tensor R0 := fun _ => x

def budgetArgs (weight cap : Fin m → ℝ) (b ε : ℝ) : Tuple Tensor [Vec m, Vec m, R0, R0] :=
  .cons (fun o => weight (o 0)) (.cons (fun o => cap (o 0))
    (.cons (scalar b) (.cons (scalar ε) .nil)))

private theorem weightedCapsSq_eval (weight cap : Fin m → ℝ) (o : Coord []) :
    let env : Tuple Tensor [Vec m, Vec m] := .cons (fun u => weight (u 0))
      (.cons (fun u => cap (u 0)) .nil)
    (weightedCapsSq .here (.next .here)).eval env o = ∑ i, weight i * (cap i) ^ 2 := by
  intro env
  change (∑ u : Coord [m], ∑ v : Coord [m],
    (weight (u 0) * (cap (v 0)) ^ 2) *
      ((if ((u 0).val : ℤ) - (v 0).val = 0 then 1 else 0 : ℤ) : ℝ)) = _
  simp_rw [sumVector]
  change (∑ u : Fin m, ∑ v : Fin m,
    (weight u * (cap v) ^ 2) *
      ((if (u.val : ℤ) - v.val = 0 then 1 else 0 : ℤ) : ℝ)) = _
  have h (i j : Fin m) : (i.val : ℤ) - j.val = 0 ↔ i = j := by
    simp [sub_eq_zero, Fin.ext_iff]
  simp [h, mul_ite]

private theorem rowBudget_eval (weight cap : Fin m → ℝ) (b ε : ℝ) :
    (rowBudget m).eval (budgetArgs weight cap b ε) = .cons (scalar (b + ε))
      (.cons (scalar (b ^ 2 - (∑ i, weight i * (cap i) ^ 2) + ε)) .nil) := by
  let env : Tuple Tensor [Vec m, Vec m] := .cons (fun u => weight (u 0))
    (.cons (fun u => cap (u 0)) .nil)
  let charge := (weightedCapsSq .here (.next .here)).eval env
  change Tuple.cons (scalar (∑ _ : Coord [], ∑ _ : Coord [], (b + ε)))
    (.cons (scalar (∑ u : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (b ^ 2 - charge u + ε))) .nil) = _
  have hcharge (u : Coord []) : charge u = ∑ i, weight i * (cap i) ^ 2 :=
    weightedCapsSq_eval weight cap u
  simp [Coord, hcharge]

private theorem scalar_forall (P : Prop) : (∀ _ : Coord [], P) ↔ P :=
  ⟨fun h => h (fun i => Fin.elim0 i), fun h _ => h⟩

theorem rowBudget_iff (weight cap : Fin m → ℝ) (b : ℝ) :
    (∀ ε : ℝ, 0 < ε → allPositive [[], []] ((rowBudget m).eval (budgetArgs weight cap b ε))) ↔
      0 ≤ b ∧ (∑ i, weight i * (cap i) ^ 2) ≤ b ^ 2 := by
  simp only [rowBudget_eval, allPositive, scalar, scalar_forall, and_true, imp_and, forall_and,
    ← nonnegative_iff_positive_slack, sub_nonneg]

/-- A finite maximum of the outer radial and height endpoints bounds every
solid cell of the mesh. The empty mesh has radius zero. -/
def meshRadius (M : CellMesh) : ℝ :=
  (Finset.univ.sup fun K : Fin M.count => Real.toNNReal ((M.box K).r₂ + (M.box K).z₂) : ℝ≥0)

theorem meshRadius_nonneg (M : CellMesh) : 0 ≤ meshRadius M := NNReal.coe_nonneg _

theorem norm_le_meshRadius {M : CellMesh} {K : Fin M.count} {y : Space}
    (hy : y ∈ (M.box K).solid) : ‖y‖ ≤ meshRadius M := by
  have hr : 0 ≤ CellCert.CellAnalysis.cylRadius y := Real.sqrt_nonneg _
  have hsq : ‖y‖ ^ 2 = (CellCert.CellAnalysis.cylRadius y) ^ 2 + (|cylHeight y|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, CellCert.CellAnalysis.cylRadius,
      Real.sq_sqrt (by positivity), sq_abs]
    rfl
  have hle : ‖y‖ ≤ CellCert.CellAnalysis.cylRadius y + |cylHeight y| := by
    apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg hr (abs_nonneg _))).mp
    rw [hsq, add_sq]
    nlinarith only [mul_nonneg hr (abs_nonneg (cylHeight y))]
  have endpoint : Real.toNNReal ((M.box K).r₂ + (M.box K).z₂) ≤
      Finset.univ.sup (fun K : Fin M.count => Real.toNNReal ((M.box K).r₂ + (M.box K).z₂)) :=
    Finset.le_sup (f := fun K : Fin M.count => Real.toNNReal ((M.box K).r₂ + (M.box K).z₂))
      (Finset.mem_univ K)
  exact hle.trans ((add_le_add hy.2.1 hy.2.2.2).trans ((Real.le_coe_toNNReal _).trans endpoint))

/-- The actual row field is a finite mixture of generators supported in the mesh. -/
theorem rowField_zero_outside {D : CellLayerData k C nE nM} {τ : ℝ}
    (rows : Instance.IsRowInstance D τ) (a : Fin D.cert.rowCount)
    (σ : ℝ) (y : Space) (hy : meshRadius D.mesh < ‖y‖) : D.cert.rowField a σ y = 0 := by
  have outside (K : Fin D.mesh.count) : y ∉ (D.mesh.box K).solid :=
    fun h => hy.not_ge (norm_le_meshRadius h)
  rw [rows.rowField_eq, RowValues.rowFieldOf]
  apply Finset.sum_eq_zero
  intro j _
  have zero : D.rows.generatorField D.mesh.box D.azimuthOrder j σ y = 0 := by
    unfold RowValues.generatorField CellVecField.field
    exact Finset.sum_eq_zero (fun K _ => Set.indicator_of_notMem (outside K) _)
  rw [zero, smul_zero]

/-- Componentwise enclosures of the actual row pairings suffice for the
weighted row norm. Compact support removes any exterior charge. -/
theorem rows_le_of_pairing_checks {D : CellLayerData k C nE nM} {τ b : ℝ}
    (rows : Instance.IsRowInstance D τ) (F : ℝ → Space → Space)
    (cap : Fin D.cert.rowCount → ℝ)
    (pairs : ∀ a, OffsetEnclosure.PairingChecks degree (meshRadius D.mesh) 0 (cap a) F (D.cert.rowField a))
    (budget : ∀ ε : ℝ, 0 < ε → allPositive [[], []]
      ((rowBudget D.cert.rowCount).eval (budgetArgs D.cert.rowWeight cap b ε))) :
    D.cert.rows F ≤ b := by
  obtain ⟨hb, hcost⟩ := (rowBudget_iff D.cert.rowWeight cap b).1 budget
  have weight_nonneg (a : Fin D.cert.rowCount) : 0 ≤ D.cert.rowWeight a := by
    rw [rows.rowWeight_eq, RowValues.rowWeightOf]
    exact div_nonneg (rows.values.weight_pos _ _ (rows.values.row_tested a)).le rows.coercivity_pos.le
  have pairing_le (a : Fin D.cert.rowCount) : |periodPairing F (D.cert.rowField a)| ≤ cap a := by
    rw [OffsetEnclosure.periodPairing_eq_ballPairing_of_right (rowField_zero_outside rows a)]
    simpa only [sub_zero] using (pairs a).bound_pairing (meshRadius_nonneg D.mesh)
  change Real.sqrt (∑ a, D.cert.rowWeight a * (periodPairing F (D.cert.rowField a)) ^ 2) ≤ b
  refine Real.sqrt_le_iff.mpr ⟨hb, (Finset.sum_le_sum fun a _ => ?_).trans hcost⟩
  have hsq : (periodPairing F (D.cert.rowField a)) ^ 2 ≤ (cap a) ^ 2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg ((abs_nonneg _).trans (pairing_le a))]
    exact pairing_le a
  exact mul_le_mul_of_nonneg_left hsq (weight_nonneg a)

/-- The enclosure tests use the decoded defect and each decoded row as their
actual pairing inputs. The budget uses the same weights as the paper. -/
theorem defect_rows_of_pairing_checks {D : CellLayerData k C nE nM} {τ : ℝ}
    (rows : Instance.IsRowInstance D τ)
    (cap : (Fin k → ℝ) → Fin D.cert.rowCount → ℝ)
    (pairs : ∀ q ∈ D.cert.params, ∀ a,
      OffsetEnclosure.PairingChecks degree (meshRadius D.mesh) 0 (cap q a)
        (D.cert.defect q) (D.cert.rowField a))
    (budget : ∀ q ∈ D.cert.params, ∀ ε : ℝ, 0 < ε → allPositive [[], []]
      ((rowBudget D.cert.rowCount).eval (budgetArgs D.cert.rowWeight (cap q) (D.cert.defectRowBound q) ε))) :
    ∀ q ∈ D.cert.params, D.cert.rows (D.cert.defect q) ≤ D.cert.defectRowBound q :=
  fun q hq => rows_le_of_pairing_checks rows (D.cert.defect q) (cap q) (pairs q hq) (budget q hq)

/-- Recover the row instance from the shared packed table before applying the
pairing and weighted budget checks. -/
theorem defect_rows_of_witness (s : RowActuators.Layout n) (w : (CertificateScalars.certificate s).witness)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM)
    (count : D.mesh.count = n) (F : GivenShape.GivenShapeEntry s.rowShift.shift.chart.parameters) :
    let d := CertificateScalars.decodedData s w.val reps D count F
    ∀ cap : (Fin s.rowShift.shift.chart.parameters → ℝ) → Fin d.cert.rowCount → ℝ,
      (∀ q ∈ d.cert.params, ∀ a, OffsetEnclosure.PairingChecks degree (meshRadius d.mesh) 0
        (cap q a) (d.cert.defect q) (d.cert.rowField a)) →
      (∀ q ∈ d.cert.params, ∀ ε : ℝ, 0 < ε → allPositive [[], []]
        ((rowBudget d.cert.rowCount).eval (budgetArgs d.cert.rowWeight (cap q) (d.cert.defectRowBound q) ε))) →
      ∀ q ∈ d.cert.params, d.cert.rows (d.cert.defect q) ≤ d.cert.defectRowBound q := by
  intro d cap pairs budget
  let base := ShapeCandidate.baseWitness s (CertificateScalars.shapeWitness s w)
  have h := RowInstance.isRowInstance_of_witness s.rowShift (RowActuators.rowInstanceWitness s base) D count
  have rows : Instance.IsRowInstance d (RowInstance.weightCap s.rowShift (RowActuators.rowData s base.val)) :=
    ⟨h.values, h.rowField_eq, h.rowWeight_eq, h.coercivity_pos, h.rowBound_nonneg, h.rowBound_ge⟩
  exact defect_rows_of_pairing_checks rows cap pairs budget

end
end AlpogeBuckmaster.Translation.DefectRows
