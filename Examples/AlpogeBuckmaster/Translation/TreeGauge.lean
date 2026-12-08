import Translation.TreeGaugeChecks
import Translation.TreeGaugeKernel

namespace AlpogeBuckmaster.Translation.TreeGauge
open NumericalCertificates RealNode
open Breakdown.CertCell Breakdown.CellCert.CellCoordinates
noncomputable section

variable {k : ℕ} {C : Type} {nE nM : ℕ} {D : CellLayerData k C nE nM}
    {R : CellCalculus.CellCalculusEntry D} {T : TreeEntry D R}
    {rows variableRows : Fin D.mesh.count → ℕ} {slaved : ℕ}

/-- Deleted masks use only the finite row IDs and class labels. -/
def deletedFlags (a : Codes T.gauge.count keys) (e : KernelLayout T rows variableRows slaved)
    (id : ∀ K, Fin (variableRows K) → Fin keys) (K : Fin D.mesh.count) :
    Tensor (Flags (variableRows K)) :=
  fun u =>
    let d := (e.variableRow K).symm (u 0)
    if ∃ c, a.labels c = d.1.1 ∧ a.deleted c = id K (u 0) then 1 else 0

theorem deletedFlags_matches (a : Codes T.gauge.count keys) (e : KernelLayout T rows variableRows slaved)
    (id : ∀ K, Fin (variableRows K) → Fin keys) (dictionary : Fin keys → SkeletonKey)
    (m : CodesMatch T.gauge a dictionary) (unique : Function.Injective dictionary)
    (key : ∀ K d, dictionary (id K (e.variableRow K d)) = rowKey R ⟨K,d⟩)
    (K : Fin D.mesh.count) (d : CellVariable R K) :
    deletedFlags a e id K (vecCoord (e.variableRow K d)) = 0 ↔
      ¬ T.gauge.DeletedOmitted d.1.1 (rowKey R ⟨K,d⟩) := by
  change (if ∃ c, a.labels c = ((e.variableRow K).symm (e.variableRow K d)).1.1 ∧
      a.deleted c = id K (e.variableRow K d) then (1 : ℤ) else 0) = 0 ↔ _
  rw [(e.variableRow K).symm_apply_apply]
  have deleted : T.gauge.DeletedOmitted d.1.1 (rowKey R ⟨K,d⟩) ↔
      ∃ c, a.labels c = d.1.1 ∧ a.deleted c = id K (e.variableRow K d) := by
    simp only [GaugeKey.GaugeKeyValues.DeletedOmitted,m.deleted,Prod.mk.injEq,← key K d,unique.eq_iff]
  rw [deleted]
  split
  · rename_i selected
    exact ⟨fun h => False.elim ((by decide : (1 : ℤ) ≠ 0) h),
      fun absent => False.elim (absent selected)⟩
  · rename_i absent
    exact ⟨fun _ => absent,fun _ => rfl⟩

/-- Accepted discrete tables, pressure moments, cell products and coordinate
checks establish the three paper predicates on the same tree entry. -/
theorem keyConditions_of_checks (a : Codes T.gauge.count keys) (dictionary : Fin keys → SkeletonKey)
    (codesMatch : CodesMatch T.gauge a dictionary)
    (codes : codesPass a (pressureZero ∘ dictionary) = true)
    (gaugeRows : PressureRow R ≃ Fin pressureRows)
    (skeletonRows : SkeletonRow R ≃ Fin skeletonCount)
    (d : KernelTables T rows variableRows slaved) (e : KernelLayout T rows variableRows slaved)
    (rowVec : ∀ K, CellVariable R K → T.Slaved → ℂ)
    (matrixMatch : d.Matches e rowVec) (matrixChecks : d.Passes e)
    (incidence : GaugeIncidenceChecks T.gauge) (cover : GaugeCoverChecks T.gauge gaugeRows)
    (modes : realModeCheck T e.slavedRow = true)
    (geometryCheck : ∀ ε : ℝ, 0 < ε → allPositive [[skeletonCount]]
      ((geometry skeletonCount).eval (geometryTests (rowKey R ∘ skeletonRows.symm) ε))) :
    T.GaugeKeyConditions ∧ T.RealKeyConditions ∧ T.GaugeRowTransport rowVec := by
  have code := of_decide_eq_true (Bool.and_eq_true_iff.mp codes).1
  have pressure (j : Fin T.gauge.count) : pressureZero (T.gauge.deletedKey j).2 = true := by
    rw [codesMatch.deleted]
    exact (code j).2.2.2.2.2
  obtain ⟨weight,eq⟩ := gaugeIncidence_of_checks T.gauge pressure incidence
  refine ⟨⟨gaugeValues_of_checks T.gauge a dictionary codesMatch codes weight eq,
      KernelTables.kernel matrixMatch matrixChecks, KernelTables.credit matrixMatch matrixChecks, ?_⟩,
    realKeyConditions_of_checks T e.slavedRow skeletonRows modes geometryCheck,
    KernelTables.transport matrixMatch matrixChecks⟩
  intro K data hp
  let r : PressureRow R := ⟨⟨K,data⟩,(pressureZero_iff _).mpr hp⟩
  exact gaugeCover_of_checks T gaugeRows cover r

end
end AlpogeBuckmaster.Translation.TreeGauge
