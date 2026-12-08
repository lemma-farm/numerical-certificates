import Certificate.AdjointDefectEnergyBundle
import Translation.AdjointDefectRowBudgets

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode Breakdown
open private scalarInputs from Certificate.AdjointDefectEnergyBundle
noncomputable section

set_option maxHeartbeats 550000

private theorem fold_mem (checks : List (Region P T)) (last : Region P T) (w : Tensor P)
    (xs : Tuple Tensor T) (pass : (checks.foldr Region.inter last).Mem w xs)
    (r : Region P T) (hr : r ∈ checks) : r.Mem w xs := by
  induction checks with
  | nil => simp at hr
  | cons c cs ih =>
    have h := (Region.inter_mem _ _ _ _).mp pass
    rcases List.mem_cons.mp hr with eq | rem
    · simpa only [eq] using h.1
    · exact ih h.2 rem

attribute [local irreducible] Region.Mem

/-- Each radial profile reuses exactly the aggregate row candidate. -/
def energyWitnessOfBundle (layouts : List (EnergyLayout P m k)) (b : BudgetLayout P k) (j : Fin k)
    (w : (energyBundle layouts b j).witness) (s : EnergyLayout P m k) (hs : s ∈ layouts) :
    (energyCertificate s).witness :=
  ⟨w.val, fun xs h =>
    fold_mem _ _ _ _ (w.property xs h) _
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s,hs,rfl⟩))⟩

theorem budgets_of_bundle (layouts : List (EnergyLayout P m k)) (b : BudgetLayout P k) (j : Fin k)
    (w : (energyBundle layouts b j).witness) :
    ∀ ε > 0, (rowBudgets b j).Mem w.val (.cons (fun _ => ε) .nil) := by
  intro ε he
  let xs : Tuple Tensor (Tests k) := .cons (fun _ => ε) (.cons (fun _ => 0)
    (.cons (fun _ => 0) (.cons (fun _ => 0) .nil)))
  have premise : (energyBundle layouts b j).premise.Mem w.val xs := by
    unfold Region.Mem
    exact ⟨fun _ => he, trivial⟩
  have checked := fold_mem _ _ _ _ (w.property xs premise) (budgetOnRadialQuery b j)
    List.mem_cons_self
  unfold budgetOnRadialQuery Region.Mem at checked
  rw [TensorMap.pipeMaps_eval] at checked
  unfold Region.Mem
  exact checked

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
