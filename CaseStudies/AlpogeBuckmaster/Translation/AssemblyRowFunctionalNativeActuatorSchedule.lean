import Translation.AssemblyRowFunctionalNativeActuatorSample
import Translation.AssemblyRowFunctionalNativeActuatorGroupProgram
import Translation.AssemblyRowFunctionalNativeActuatorCapViews
import Translation.AssemblyRowFunctionalNativeActuatorBudget
import Translation.AssemblyRowFunctionalNativeActuatorViews

namespace AlpogeBuckmaster.Translation.AssemblyRows.NativeProgram

open NumericalCertificates RealNode ComplexNode AssemblyCellBlocks.Packed InstanceModel
open Breakdown.CellCert.CellAnalysis CellPolynomials
noncomputable section

/-- This schedule enumerates active labels, off-row labels and group indices
from the same static assembly plan as the actual block decoder. -/
structure PackedActuatorLayout (p : CellPlan n) (P : TensorTy) (vars : Fin n → ℕ) (k degree : ℕ) where
  tables : p.Inputs P vars k
  envelopes : PackedRowEnvelopeViews p P k degree
  walls : Fin n → TensorMap [P] [Vec 4]
  actual : ActuatorSupport.Layout P n k
  approximants : ActuatorModelLayout P n k
  modelLayout : Layout n
  model : TensorMap [P] [Data modelLayout]

variable {p : CellPlan n} (l : PackedActuatorLayout p P vars k degree)

def PackedActuatorLayout.active (K : Fin n) : Finset Label :=
  actuatorLabels (p.cell vars K) (l.tables.codes K)

def PackedActuatorLayout.envelopeMoments (K : Fin n) : List (TensorMap [P] [R0]) :=
  (l.active K).toList.flatMap fun ι =>
    (List.finRange k).map fun i => envelopeCost (l.walls K) (l.envelopes.lookup K ι i)

def PackedActuatorLayout.pointRegion (m : ℕ) (K : Fin n) (ι : Label) (i : Fin k) : Region P Tests :=
  let diff := actuatorSampleDifference l.actual l.approximants (l.walls K) m K i ι
  pointCheck diff (l.walls K) (l.envelopes.lookup K ι i)

def PackedActuatorLayout.offRegion (m : ℕ) (K : Fin n) (a : Fin (p.rows K)) (i : Fin k) : Region P Tests :=
  offCheck (actuatorSampleDifference l.actual l.approximants (l.walls K) m K i
    (actuatorRowLabel (l.tables.codes K) a))

def PackedActuatorLayout.budgetRegion (K : Fin n) : Region P Tests :=
  actuatorBudgetCheck (actuatorCapView p vars l.tables.blocks K) (l.envelopeMoments K)

def PackedActuatorLayout.groupRegion (m : ℕ) (K : Fin n)
    (g : Fin (l.tables.couplingCodes K).groups) (curl : Bool) : Region P Tests :=
  let ι := AssemblyCouplingPacked.selected (p.cell vars K) ((l.tables.couplingCodes K).groupHarmonics g)
  groupCheck (groupModelTerms curl l.modelLayout l.model (l.walls K) K m ι)
    (groupCapView (l.tables.coupling K) g curl)

def PackedActuatorLayout.cellRegions (m : ℕ) (K : Fin n) : List (Region P Tests) :=
  l.budgetRegion K :: (
    ((l.active K).toList.flatMap (fun ι => (List.finRange k).map (l.pointRegion m K ι))) ++
    (((List.finRange (p.rows K)).filter fun a => actuatorRowLabel (l.tables.codes K) a ∉ l.active K).flatMap
      fun a => (List.finRange k).map (l.offRegion m K a)) ++
    (List.finRange (l.tables.couplingCodes K).groups).flatMap fun g =>
      [l.groupRegion m K g false, l.groupRegion m K g true])

def PackedActuatorLayout.regions (m : ℕ) : List (Region P Tests) :=
  (List.finRange n).flatMap (l.cellRegions m)

def PackedActuatorLayout.certificate (m : ℕ) : Certificate P Tests :=
  NativeProgram.certificate (l.regions m)

private theorem PackedActuatorLayout.inRegions (m : ℕ) (K : Fin n) (region : Region P Tests)
    (h : region ∈ l.cellRegions m K) : region ∈ l.regions m := by
  exact List.mem_flatMap.mpr ⟨K,List.mem_finRange K,h⟩

theorem PackedActuatorLayout.budget_mem (m : ℕ) (K : Fin n) : l.budgetRegion K ∈ l.regions m := by
  apply l.inRegions m K
  exact List.mem_cons_self

theorem PackedActuatorLayout.point_mem (m : ℕ) (K : Fin n) (ι : Label) (i : Fin k)
    (hi : ι ∈ l.active K) : l.pointRegion m K ι i ∈ l.regions m := by
  apply l.inRegions m K
  simp only [PackedActuatorLayout.cellRegions, List.mem_cons, List.mem_append]
  exact Or.inr (Or.inl (Or.inl (List.mem_flatMap.mpr
    ⟨ι,Finset.mem_toList.mpr hi,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩⟩)))

theorem PackedActuatorLayout.off_mem (m : ℕ) (K : Fin n) (a : Fin (p.rows K)) (i : Fin k)
    (ho : actuatorRowLabel (l.tables.codes K) a ∉ l.active K) : l.offRegion m K a i ∈ l.regions m := by
  apply l.inRegions m K
  simp only [PackedActuatorLayout.cellRegions, List.mem_cons, List.mem_append]
  exact Or.inr (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨a,List.mem_filter.mpr ⟨List.mem_finRange a,decide_eq_true ho⟩,
    List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩⟩)))

theorem PackedActuatorLayout.group_mem (m : ℕ) (K : Fin n)
    (g : Fin (l.tables.couplingCodes K).groups) (curl : Bool) : l.groupRegion m K g curl ∈ l.regions m := by
  apply l.inRegions m K
  simp only [PackedActuatorLayout.cellRegions, List.mem_cons, List.mem_append]
  refine Or.inr (Or.inr (List.mem_flatMap.mpr ⟨g,List.mem_finRange g,?_⟩))
  cases curl <;> simp

private theorem sumFlatMap (xs : List α) (f : α → List ℝ) :
    (xs.flatMap f).sum = (xs.map fun i => (f i).sum).sum := by
  induction xs with
  | nil => rfl
  | cons i tail ih =>
    rw [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

theorem PackedActuatorLayout.budget_sound (m : ℕ) (K : Fin n)
    (w : (l.certificate m).witness) (valid : IsCellBox (CellLeafQuery.decodeBox (l.walls K) w.val)) :
    (∑ ι ∈ l.active K, ∑ i : Fin k,
      let B := CellLeafQuery.decodeBox (l.walls K) w.val
      let E := decodeCellPoly degree (read (l.envelopes.lookup K ι i) w.val)
      (polynomialPairing B E E).re) ≤ scalar (actuatorCapView p vars l.tables.blocks K) w.val := by
  have h := budget_of_projection (actuatorCapView p vars l.tables.blocks K) (l.envelopeMoments K)
    (l.regions m) w (l.budget_mem m K)
  refine (le_of_eq ?_).trans h
  unfold PackedActuatorLayout.envelopeMoments
  rw [List.map_flatMap, sumFlatMap]
  rw [← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
  apply Finset.sum_congr rfl
  intro ι _
  rw [List.map_map, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  apply Finset.sum_congr rfl
  intro i _
  exact (envelopeCost_at (l.walls K) (l.envelopes.lookup K ι i) w.val valid).symm

end
end AlpogeBuckmaster.Translation.AssemblyRows.NativeProgram
