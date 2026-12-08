import Certificate.AssemblyPotentialNativeLocal
import Translation.AssemblyPotentialNativeCharges
import Translation.AssemblyPotentialLocal

namespace AlpogeBuckmaster.Translation.AssemblyPotential

open NumericalCertificates RealNode Breakdown.CertCell Assembly CellCalculus
open CellReductionCredit
open AssemblyRows (StrictMargins WeakMargins)
open private strictTests weakTests from Certificate.AssemblyPotentialNativeLocal
open private marginTable from Translation.AssemblyRowFunctionalBudgets
noncomputable section

variable (s : LocalOperands P n) (w : s.certificate.witness)

private theorem local_mem (K : Fin n) {r : Region P [R0]} (hr : r ∈ s.cellRegions K) :
    r ∈ s.regions :=
  List.mem_flatMap.mpr ⟨K, List.mem_finRange K, hr⟩

private theorem strict_sound {I : Type} [Fintype I] (f : I → ScalarMap P)
    (h : ∀ i, positive (f i) ∈ s.regions) :
    StrictMargins (fun i => scalarAt (f i) w.val) := by
  refine ⟨fun o => ?_, trivial⟩
  exact positive_of_witness s.regions w _ (h ((Fintype.equivFin I).symm (o 0)))

private theorem weak_sound {I : Type} [Fintype I] (f : I → ScalarMap P)
    (h : ∀ i, weak (constant 0) (f i) ∈ s.regions) :
    WeakMargins (fun i => scalarAt (f i) w.val) := by
  apply weakMargins_of_nonneg
  intro i
  have hp := (CreditEval.weakOrder_iff _ _).mp
    (weak_of_witness s.regions w (constant 0) (f i) (h i))
  simpa only [constant_eval, Int.cast_zero] using hp

private theorem mem_strictTests (f : Fin m → ScalarMap P) (i : Fin m) :
    positive (f i) ∈ strictTests f :=
  List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

private theorem mem_weakTests (f : Fin m → ScalarMap P) (i : Fin m) :
    weak (constant 0) (f i) ∈ weakTests f :=
  List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

theorem LocalOperands.strictHeader_of_witness (K : Fin n) :
    StrictMargins (fun i => scalarAt (s.strictHeader K i) w.val) := by
  apply strict_sound s w
  intro i
  apply local_mem s K
  unfold LocalOperands.cellRegions
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (mem_strictTests _ i))))

theorem LocalOperands.weakHeader_of_witness (K : Fin n) :
    WeakMargins (fun i => scalarAt (s.weakHeader K i) w.val) := by
  apply weak_sound s w
  intro i
  apply local_mem s K
  unfold LocalOperands.cellRegions
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (mem_weakTests _ i))))

private theorem resolved_mem (K : Fin n) {ι : ℤ × ℤ} (hi : ι ∈ s.resolved K)
    {r : Region P [R0]} (hr : r ∈ strictTests (s.balance K ι) ++ weakTests (s.resolvedCost K ι)) :
    r ∈ s.regions := by
  apply local_mem s K
  unfold LocalOperands.cellRegions
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨ι, Finset.mem_toList.mpr hi, hr⟩)))

theorem LocalOperands.balance_of_witness (K : Fin n) {ι : ℤ × ℤ} (hi : ι ∈ s.resolved K) :
    StrictMargins (fun i => scalarAt (s.balance K ι i) w.val) :=
  strict_sound s w _ fun i => resolved_mem s K hi (List.mem_append_left _ (mem_strictTests _ i))

theorem LocalOperands.resolvedCost_of_witness (K : Fin n) {ι : ℤ × ℤ} (hi : ι ∈ s.resolved K) :
    WeakMargins (fun i => scalarAt (s.resolvedCost K ι i) w.val) :=
  weak_sound s w _ fun i => resolved_mem s K hi (List.mem_append_right _ (mem_weakTests _ i))

private theorem group_mem (K : Fin n) (g : Fin (s.groups K)) {r : Region P [R0]}
    (hr : r ∈ positive (s.group K g.val 2) :: weakTests (s.weakGroup K g.val)) :
    r ∈ s.regions := by
  apply local_mem s K
  unfold LocalOperands.cellRegions
  simp only [List.mem_append]
  exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, hr⟩))

theorem LocalOperands.groupStrict_of_witness (K : Fin n) :
    StrictMargins (fun g : Fin (s.groups K) => scalarAt (s.group K g.val 2) w.val) :=
  strict_sound s w _ fun g => group_mem s K g List.mem_cons_self

theorem LocalOperands.groupWeak_of_witness (K : Fin n) (g : Fin (s.groups K)) :
    WeakMargins (fun i => scalarAt (s.weakGroup K g.val i) w.val) :=
  weak_sound s w _ fun i => group_mem s K g (List.mem_cons_of_mem _ (mem_weakTests _ i))

theorem LocalOperands.allowance_of_witness (K : Fin n) {ι : ℤ × ℤ} (hi : ι ∈ s.band K) :
    WeakMargins (fun i => scalarAt (s.allowance K ι i) w.val) := by
  apply weak_sound s w
  intro i
  apply local_mem s K
  unfold LocalOperands.cellRegions
  simp only [List.mem_append]
  exact Or.inr (List.mem_flatMap.mpr ⟨ι, Finset.mem_toList.mpr hi, mem_weakTests _ i⟩)

end
end AlpogeBuckmaster.Translation.AssemblyPotential
