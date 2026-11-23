import Translation.AssemblyEliminationRange
import Translation.AssemblyRowFunctionalBudgets
import Auxiliary.TreeGaugeKernel

namespace AlpogeBuckmaster.Translation.AssemblyRows
open NumericalCertificates RealNode ComplexNode
open Breakdown.CertCell Assembly CellCalculus Matrix
open Breakdown (cnormSq)
open Breakdown.CellCert.CellAnalysis (CellScalars)
open MeasureTheory
open AssemblyElimination (RangeColumn rowRangeMatrix rowRangeMatrix_covers)
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R}

/-- The paper's row functional evaluated on each coordinate of the same cell calculus entry. -/
def rowFunctionalMatrix (A : AssemblyEntry D R) (K : Fin D.mesh.count) :
    Matrix (Fin (A.blocks K).rowCount) (CellVars D R K) ℂ := by
  classical
  exact fun i v =>
    let B := A.blocks K
    let label := B.rowLabel i
    let test := rowTestPoly D K B i
    match v with
    | .inl (.inl ⟨ι, d⟩) =>
      let L := (R.layouts K).layout ι.1
      (if ι.1 = label then
        ownRowVector L (labelAzimuth D.azimuthOrder ι.1 : ℝ)
          (2 * Real.pi * (labelTime ι.1 : ℝ) * D.model.periodInverse) test d
       else 0) +
      couplingRowVector L (modelVelocity D K (label - ι.1)) (modelVorticity D K (label - ι.1)) test d
    | .inr (.inl l) =>
      actuatorRow D K label test (B.actuatorModel (l : ℕ))
    | _ => 0

theorem rowFunctionalMatrix_apply (A : AssemblyEntry D R) (K : Fin D.mesh.count)
    (i : Fin (A.blocks K).rowCount) (x : CellVars D R K → ℂ) :
    (rowFunctionalMatrix A K *ᵥ x) i =
      (∑ ι : D.mesh.resolved K, if ι.1 = (A.blocks K).rowLabel i then
          ∑ d, ownRowVector ((R.layouts K).layout ι.1) (labelAzimuth D.azimuthOrder ι.1 : ℝ)
            (2 * Real.pi * (labelTime ι.1 : ℝ) * D.model.periodInverse)
            (rowTestPoly D K (A.blocks K) i) d * restrictData D R K ι x d
        else 0)
      + ∑ ι' : D.mesh.resolved K, ∑ d, couplingRowVector ((R.layouts K).layout ι'.1)
          (modelVelocity D K ((A.blocks K).rowLabel i - ι'.1))
          (modelVorticity D K ((A.blocks K).rowLabel i - ι'.1))
          (rowTestPoly D K (A.blocks K) i) d * restrictData D R K ι' x d
      + ∑ l, x (Sum.inr (Sum.inl l)) * actuatorRow D K ((A.blocks K).rowLabel i)
          (rowTestPoly D K (A.blocks K) i) ((A.blocks K).actuatorModel (l : ℕ)) := by
  classical
  unfold mulVec dotProduct
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sum_type]
  simp only [rowFunctionalMatrix, restrictData, zero_mul, Finset.sum_const_zero, add_zero, add_mul,
    Finset.sum_add_distrib]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro ι _
    split_ifs <;> simp
  · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Row map agreement is checked on the common row-range columns, including gauge
and head directions and the independent coordinates. -/
def RowMapChecks (A : AssemblyEntry D R) (W : RowEntry D R T) (width : Fin D.mesh.count → ℕ)
    (column : ∀ K, RangeColumn T K ≃ Fin (width K)) : Prop :=
  ∀ K, TreeGauge.EntriesVanish
    (fun o : Coord [(A.blocks K).rowCount, width K] =>
      letI := T.slavedFintype
      (((A.blocks K).rowMap - rowFunctionalMatrix A K) * rowRangeMatrix W K) (o 0) ((column K).symm (o 1)))

theorem rowMap_on_rowRange {A : AssemblyEntry D R} {W : RowEntry D R T}
    {width : Fin D.mesh.count → ℕ} {column : ∀ K, RangeColumn T K ≃ Fin (width K)}
    (h : RowMapChecks A W width column) (K : Fin D.mesh.count) (x : CellVars D R K → ℂ)
    (hx : InRowRange W K x) :
    (A.blocks K).rowMap *ᵥ x = rowFunctionalMatrix A K *ᵥ x := by
  let _ : Fintype T.Slaved := T.slavedFintype
  have vanish : ((A.blocks K).rowMap - rowFunctionalMatrix A K) * rowRangeMatrix W K = 0 := by
    ext i j
    have hz := (h K).at i (column K j)
    change (((A.blocks K).rowMap - rowFunctionalMatrix A K) * rowRangeMatrix W K)
      i ((column K).symm (column K j)) = 0 at hz
    simpa only [Equiv.symm_apply_apply, Matrix.zero_apply] using hz
  obtain ⟨a, ha⟩ := rowRangeMatrix_covers W K x hx
  apply sub_eq_zero.mp
  rw [← sub_mulVec, ha, mulVec_mulVec, vanish, zero_mulVec]

/-- Analytic and budget inputs for the row functionals on the decoded assembly tables. -/
structure RowFunctionalInputs (A : AssemblyEntry D R) (P : CouplingEntries D R) : Prop where
  cell_conditions : CellCalculusConditions D R
  budgets : RowBudgetChecks A P
  coverage : RowCoverChecks A P
  tests_valid : ∀ K i,
    IsTestSolenoidal (D.mesh.box K) (labelAzimuth D.azimuthOrder ((A.blocks K).rowLabel i) : ℝ) (rowTestPoly D K (A.blocks K) i) ∧
    IsAxisRegularTest (D.mesh.box K) (labelAzimuth D.azimuthOrder ((A.blocks K).rowLabel i) : ℝ) (rowTestPoly D K (A.blocks K) i) ∧
    IsTestOfShape (D.mesh.box K) ((R.layouts K).layout ((A.blocks K).rowLabel i)).degSide (rowTestPoly D K (A.blocks K) i) ∧
    ((R.layouts K).layout ((A.blocks K).rowLabel i)).degSide + 2 ≤ ((R.layouts K).layout ((A.blocks K).rowLabel i)).degCoef ∧
    IsPressureSegmentation ((R.layouts K).layout ((A.blocks K).rowLabel i))
  actuator_err : ∀ K, ∑ ι ∈ (A.blocks K).actuatorRows, ∫ p in (D.mesh.box K).rect, p.1 * ∑ l, ∑ c : Fin 3,
      ‖labelVel D.azimuthOrder ι (D.cert.actuator l) p c - labelVel D.azimuthOrder ι ((A.blocks K).actuatorModel (l : ℕ)) p c‖ ^ 2
    ≤ (A.blocks K).actuatorErr
  actuator_model_regular : ∀ K l ι c,
    AEStronglyMeasurable (fun p => labelVel D.azimuthOrder ι ((A.blocks K).actuatorModel l) p c)
      (volume.restrict (D.mesh.box K).rect) ∧
    IntegrableOn (fun p => p.1 * ‖labelVel D.azimuthOrder ι ((A.blocks K).actuatorModel l) p c‖ ^ 2) (D.mesh.box K).rect
  actuator_off_rows : ∀ K i, (A.blocks K).rowLabel i ∉ (A.blocks K).actuatorRows → ∀ l,
    actuatorRow D K ((A.blocks K).rowLabel i) (rowTestPoly D K (A.blocks K) i) (D.cert.actuator l)
      = actuatorRow D K ((A.blocks K).rowLabel i) (rowTestPoly D K (A.blocks K) i) ((A.blocks K).actuatorModel (l : ℕ))
  group_velocity : ∀ K g, ∀ p ∈ (D.mesh.box K).rect, ∀ σ θ : ℝ,
    cnormSq (fun a => ∑ α ∈ (P.potential K).groupHarmonics g,
        labelPhase D.azimuthOrder α σ θ * modelVelocity D K α p a)
      ≤ (P.potential K).groupVel g ^ 2
  group_curl : ∀ K g, ∀ p ∈ (D.mesh.box K).rect, ∀ σ θ : ℝ,
    cnormSq (fun a => ∑ α ∈ (P.potential K).groupHarmonics g,
        labelPhase D.azimuthOrder α σ θ * modelVorticity D K α p a)
      ≤ (P.potential K).groupCurl g ^ 2
  period_box : ∀ q ∈ D.cert.params, ∀ K,
    |1 / D.cert.period q - D.model.periodInverse| ≤ (D.modelErrors K).periodInverse

/-- The row map is recovered from the checked difference on the row-range columns. -/
theorem rowFunctionalConditions_of_checks {A : AssemblyEntry D R} {W : RowEntry D R T}
    {P : CouplingEntries D R} {width : Fin D.mesh.count → ℕ}
    {column : ∀ K, RangeColumn T K ≃ Fin (width K)}
    (inputs : RowFunctionalInputs A P) (checks : RowMapChecks A W width column)
    (bandMatch : ∀ K i, ∀ ι ∈ D.mesh.band K, ∀ p ∈ (D.mesh.box K).rect,
      (A.blocks K).rowBand i ι p = rowCrossTest D K (A.blocks K) i ι p)
    (tailMatch : ∀ K i, ∀ ι' ∈ D.mesh.resolved K, ∀ p ∈ (D.mesh.box K).rect, ∀ j : Fin 12,
      (A.blocks K).rowTailTest i ι' p j
        = ((CellScalars.rHat (D.mesh.box K) p : ℝ) : ℂ) * rowCrossTest D K (A.blocks K) i ι' p j
          - (D.mesh.box K).proj (if j.val < 9 then ((R.layouts K).layout ι').degCoef
                else ((R.layouts K).layout ι').degCoef - 1)
              (if j.val < 9 then ((R.layouts K).layout ι').degCoef else ((R.layouts K).layout ι').degCoef - 1)
              (fun p' => ((CellScalars.rHat (D.mesh.box K) p' : ℝ) : ℂ) * rowCrossTest D K (A.blocks K) i ι' p' j) p) :
    RowFunctionalConditions D R A P (InRowRange W) := by
  refine
    { cell_conditions := inputs.cell_conditions
      row_map := ?_
      row_band := bandMatch
      row_tail := tailMatch
      partners_leak := inputs.coverage.partners_leak
      leak_curl := fun K ι hι => sub_nonneg.mp ((inputs.budgets.leakCurl K).nonneg ⟨ι, hι⟩)
      leak_vel := fun K ι hι => sub_nonneg.mp ((inputs.budgets.leakVelocity K).nonneg ⟨ι, hι⟩)
      tests_valid := inputs.tests_valid
      rows_groups_cover := inputs.coverage.rows_groups_cover
      sources_leak := inputs.coverage.sources_leak
      actuator_pos := fun K => ⟨inputs.budgets.actuatorCost.pos K, inputs.budgets.actuatorErr.nonneg K⟩
      actuator_kappa := fun K => sub_nonneg.mp (inputs.budgets.actuatorKappa.nonneg K)
      actuator_err := inputs.actuator_err
      actuator_model_regular := inputs.actuator_model_regular
      actuator_off_rows := inputs.actuator_off_rows
      pair_slack_pos := fun K ι hι => (inputs.budgets.pairSlack K).pos ⟨ι, hι⟩
      box_strain_pair := fun K ι hι hi =>
        sub_nonneg.mp ((inputs.budgets.boxStrainPair K).nonneg ⟨ι, Finset.mem_inter.mpr ⟨hι, hi⟩⟩)
      costs_pos := fun K => ⟨(inputs.budgets.costs K).pos 0, (inputs.budgets.costs K).pos 1,
        (inputs.budgets.costs K).pos 2, (inputs.budgets.costs K).pos 3,
        fun ι hι => (inputs.budgets.frequency K).pos ⟨ι, hι⟩⟩
      leak_budget := fun K ι hι => sub_nonneg.mp ((inputs.budgets.leakBudget K).nonneg ⟨ι, hι⟩)
      box_curl_rows := fun K ι hι => sub_nonneg.mp ((inputs.budgets.boxCurl K).nonneg ⟨ι, hι⟩)
      box_velocity_rows := fun K ι hι => sub_nonneg.mp ((inputs.budgets.boxVelocity K).nonneg ⟨ι, hι⟩)
      band_allowance_rows := fun K ι hι => ⟨sub_nonneg.mp ((inputs.budgets.bandCurl K).nonneg ⟨ι, hι⟩),
        sub_nonneg.mp ((inputs.budgets.bandVelocity K).nonneg ⟨ι, hι⟩)⟩
      group_velocity := inputs.group_velocity
      group_curl := inputs.group_curl
      period_box := inputs.period_box }
  intro K i x hx
  rw [rowMap_on_rowRange checks K x hx]
  exact rowFunctionalMatrix_apply A K i x

end
end AlpogeBuckmaster.Translation.AssemblyRows
