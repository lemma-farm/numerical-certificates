import Translation.TreeRowNativeResidual
import Translation.TreeRowNative
import Translation.TreeRowNativeUnusedForms

namespace AlpogeBuckmaster.Translation.TreeRowNative
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell Assembly
open CellCalculusRecord (FiniteLayout NativeVar)
open TreeCandidate.Program TreeGauge
open private gatherViews gatherViews_at from Translation.TreeRowNativeUnusedForms
open private gateC gateC_eq from Auxiliary.TreeGaugeKernel
noncomputable section

private def selectedWeights (r : ℕ) : TensorMap [CVec r,Flags r] [CMat 1 r] :=
  tensorMap [weight, chosen] =>
    letTensor row : CMat 1 r := ∑ᵀ (i,j) over [weight[j] as z,chosen[j] as flag] =>
      Expr.fromInteger flag .complex * z;
    yieldTensors [row]

private theorem selectedWeights_at (weight : Tensor (CVec r)) (chosen : Tensor (Flags r)) (j : Fin r) :
    ((selectedWeights r).eval (.cons weight (.cons chosen .nil))).get .here (pairCoord (0 : Fin 1) j) =
      (chosen (vecCoord j) : ℂ) * weight (vecCoord j) := by
  change (∑ a : Coord [r], ∑ b : Coord [r],
    (chosen b : ℂ) * weight a * gateC j (a 0) * gateC j (b 0)) = _
  simp_rw [sumVector]
  change (∑ a : Fin r, ∑ b : Fin r, (chosen (vecCoord b) : ℂ) *
    weight (vecCoord a) * gateC j a * gateC j b) = _
  simp [gateC_eq, mul_ite]

private def negativeExcept (pivot : Fin c) : Values (CMat 1 c) (CMat 1 c) :=
  tensorMap [coef] =>
    letTensor row : CMat 1 c := ∑ᵀ (i,j) over [coef[i,j] as z] => (δ[j,.integer pivot.val] - 1) * z;
    yieldTensors [row]

private theorem negativeExcept_at (coef : Tensor (CMat 1 c)) (pivot j : Fin c) :
    read (negativeExcept pivot) coef (pairCoord (0 : Fin 1) j) =
      if j = pivot then 0 else -coef (pairCoord (0 : Fin 1) j) := by
  change (∑ a : Coord [1,c],
    (gateC j pivot - 1) * coef a * gateC (0 : Fin 1) (a 0) * gateC j (a 1)) = _
  rw [sumMatrix]
  change (∑ i : Fin 1, ∑ k : Fin c, (gateC j pivot - 1) * coef (pairCoord i k) *
    gateC (0 : Fin 1) i * gateC j k) = _
  by_cases h : j = pivot <;> simp [gateC_eq, mul_ite, h]

private def productMap (a : Values P (CMat m n)) (b : Values P (CMat n r)) :
    Values P (CMat m r) :=
  (a.pairMaps b).pipeMaps (complexProduct m n r)

private theorem productMap_at (a : Values P (CMat m n)) (b : Values P (CMat n r))
    (v : Tensor P) (i : Fin m) (j : Fin r) :
    read (productMap a b) v (pairCoord i j) = ∑ k : Fin n,
      read a v (pairCoord i k) * read b v (pairCoord k j) := by
  rw [productMap, read_pairKernel]
  exact productValue_at _ _ i j

variable {n k : ℕ} {P Q : TensorTy} {shift : RowShift.Layout n}
  {l : FiniteLayout Q shift k} {p : TreeCandidate.Static.Plan l}

/-- Fixed data and zero-coefficient selectors for one derived row. -/
structure DerivedMaps (P : TensorTy) (r c slaved : ℕ) where
  weight : Values P (CVec r)
  selected : Fin r → Bool
  relation : Values P (CMat r c)
  rows : Values P (CMat c slaved)
  actual : Values P (CMat 1 slaved)
  pivot : Fin c
  zero : Fin c → Bool

def DerivedMaps.coefficient (a : DerivedMaps P r c p.slaved) (tree : Values P p.Data) :
    Values P (CMat 1 c) :=
  let selected := tree.pipeMaps (TreeCandidate.Packed.intVector fun i => if a.selected i then 1 else 0)
  productMap ((a.weight.pairMaps selected).pipeMaps (selectedWeights r)) a.relation

theorem DerivedMaps.coefficient_at (a : DerivedMaps P r c p.slaved) (tree : Values P p.Data)
    (v : Tensor P) (j : Fin c) :
    read (a.coefficient tree) v (pairCoord (0 : Fin 1) j) =
      ∑ i ∈ (Finset.univ.filter fun i => a.selected i), read a.weight v (vecCoord i) *
        read a.relation v (pairCoord i j) := by
  rw [DerivedMaps.coefficient, productMap_at, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [read_pairKernel, selectedWeights_at, read_pipeMaps]
  have h : read (TreeCandidate.Packed.intVector (fun j : Fin r => if a.selected j then 1 else 0))
      (read tree v) = fun o => if a.selected (o 0) then 1 else 0 :=
    TreeCandidate.Packed.intVector_read _ _
  rw [h]
  cases hi : a.selected i <;> simp [hi, vecCoord]

private def DerivedMaps.reconstructed (a : DerivedMaps P r c p.slaved) (tree : Values P p.Data) :
    Values P (CMat 1 p.slaved) :=
  productMap ((a.coefficient tree).pipeMaps (negativeExcept a.pivot)) a.rows

private def DerivedMaps.projectColumn (a : DerivedMaps P r c p.slaved) (tree : Values P p.Data) (j : Fin c) :
    Values P (CMat 1 1) :=
  gatherViews tree (a.coefficient tree) id (fun _ => j)

def DerivedMaps.regions (a : DerivedMaps P r c p.slaved) (tree : Values P p.Data) :
    List (Region P (Tests p.width)) :=
  compareRow a.actual (a.reconstructed tree) ::
  compareRow (a.projectColumn tree a.pivot) (partRow P 1 false (some 0) none) ::
  ((List.finRange c).filter a.zero).map fun j =>
    compareRow (a.projectColumn tree j) (partRow P 1 false none none)

/-- A passing derived row has the prescribed pivot and zero coefficients and its exact reconstruction. -/
theorem DerivedMaps.of_mem (a : DerivedMaps P r c p.slaved) (tree : Values P p.Data) (v : Tensor P)
    (pass : ∀ r ∈ a.regions tree, ∀ ε > 0, r.Mem v (tests (fun _ => 0) ε)) :
    read (a.coefficient tree) v (pairCoord (0 : Fin 1) a.pivot) = 1 ∧
    (∀ j, a.zero j = true → read (a.coefficient tree) v (pairCoord (0 : Fin 1) j) = 0) ∧
    ∀ j, read a.actual v (pairCoord (0 : Fin 1) j) =
      -∑ i ∈ (Finset.univ.filter fun i => i ≠ a.pivot),
        read (a.coefficient tree) v (pairCoord (0 : Fin 1) i) * read a.rows v (pairCoord i j) := by
  constructor
  · have h := compareRow_at (a.projectColumn tree a.pivot) (partRow P 1 false (some 0) none) v
      (pass _ (by simp [DerivedMaps.regions])) 0
    simpa [DerivedMaps.projectColumn, gatherViews_at, partRow_at, partVec] using h
  constructor
  · intro j hj
    have mem : compareRow (width := p.width) (a.projectColumn tree j) (partRow P 1 false none none)
        ∈ a.regions tree := by
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange _,hj⟩, rfl⟩
    have h := compareRow_at (a.projectColumn tree j) (partRow P 1 false none none) v (pass _ mem) 0
    simpa [DerivedMaps.projectColumn, gatherViews_at, partRow_at, partVec] using h
  · intro j
    have h := compareRow_at a.actual (a.reconstructed tree) v (pass _ (by simp [DerivedMaps.regions])) j
    rw [h, DerivedMaps.reconstructed, productMap_at, Finset.sum_filter, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [read_pipeMaps, negativeExcept_at]
    by_cases pivot : i = a.pivot <;> simp [pivot]

/-- Choose all multiplier, datum, and embedding addresses directly from the native derived-row plan. -/
def DerivedMaps.forRow (z : Plan p) (tree : Values P p.Data) (K : Fin n) (a : NativeVar shift K)
    (relationOrder : NativeRel shift K a ≃ Fin r)
    (datumOrder : (CellCalculusLayout.layout shift (fun _ => 0) K a.1.1).Datum ≃ Fin c)
    (used : Finset (NativeRel shift K a)) (weight : Values P (CVec r)) (relation : Values P (CMat r c)) :
    DerivedMaps P r c p.slaved :=
  let L := CellCalculusLayout.layout shift (fun _ => 0) K a.1.1
  let source := fun i : Fin c => (⟨a.1,datumOrder.symm i⟩ : NativeVar shift K)
  let available i := decide (z.rank K (source i) < z.rank K a) && (z.reason K (source i)).active
  { weight
    selected := fun i => decide (i ∈ used.map relationOrder.toEmbedding)
    relation
    rows := packedRows p tree K source
    actual := packedRow p tree K a
    pivot := datumOrder a.2
    zero := fun i => isPressureDatum L (datumOrder.symm i) ||
      (decide (i ≠ datumOrder a.2) && !available i) }

end
end AlpogeBuckmaster.Translation.TreeRowNative
