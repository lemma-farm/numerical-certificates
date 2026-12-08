import Translation.AssemblyPotentialNativeCornerStatic
import Translation.AssemblyPotentialNativeCornerProgram
import Translation.AssemblyGammaNativeProjection

namespace AlpogeBuckmaster.Translation.AssemblyPotential.Packed

open NumericalCertificates RealNode
open Breakdown.CertCell Assembly CellCalculus CellCalculusRecord
open AssemblyCellBlocks.Packed
open CellReductionCredit (ScalarMap scalarAt constant)
open private bandDemand exteriorDemand from Translation.AssemblyPotentialNativeCornerBudgets
open private corners from Translation.AssemblyPotentialNativeCornerStatic
noncomputable section
set_option hygiene false

variable {n k : ℕ} {shift : RowShift.Layout n} (l : FiniteLayout P shift k)
    {p : CellPlan n} (v : p.Inputs P l.rowCount k)
    (model : InstanceModel.Layout n) (data : TensorMap [P] [InstanceModel.Data model])
    (credits : Fin l.patchCount → ℤ × ℤ)

variable (w : (cornerBudgetCertificate l v model data credits).witness)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w.val = D.mesh)

local notation "J" => fun K : Fin D.mesh.count => (Fin.cast (Eq.symm (congrArg CellMesh.count same)) K : Fin n)
local notation "R" => l.decodeWithPins w.val D same
local notation "D₀" => l.withCharges w.val D same
local notation "rs" => List.flatMap (cornerBudgetRegions l v model data credits) (List.finRange n)

variable {A : AssemblyEntry D₀ R} {Q : CouplingEntries D₀ R}
    (creditLabel : Fin (R).creditCount → ℤ × ℤ)

private theorem mem_corners (K : Fin n) (row : Fin (l.chargeRows+1))
    (demand : Fin 3 → ScalarMap P) (j : Fin 3) (x : Fin 4) :
    cornerBudgetRegion (l.chargeCorners K) row j x (demand j) ∈ corners l K row demand :=
  List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
    List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩⟩

/-- Recover each charged and uncharged corner row from the fixed schedule,
once the static operand maps have been identified with their decoded values. -/
theorem cornerBudgetCertificate_sound
    (support : ∀ K, exteriorSupport A Q creditLabel K = staticExteriorSupport l v credits (J K))
    (bandAt : ∀ K (ι : D.mesh.band K) j,
      scalarAt (bandDemandMap l v model data (J K) ι.val j) w.val = bandDemand A Q K ι.val j)
    (exteriorAt : ∀ K (ι : exteriorSupport A Q creditLabel K) j,
      scalarAt (exteriorDemandMap l v model data (J K) ι.val j) w.val = exteriorDemand A Q K ι.val j) :
    CornerBudgetChecks l w.val D same A Q creditLabel := by
  have mem (K : Fin n) {r : Region P [R0]} (h : r ∈ cornerBudgetRegions l v model data credits K) :
      r ∈ rs := List.mem_flatMap.mpr ⟨K, List.mem_finRange K, h⟩
  refine cornerBudgets_of_witness l D rs w same creditLabel
    (fun K ι => bandDemandMap l v model data (J K) ι.val)
    (fun K ι => exteriorDemandMap l v model data (J K) ι.val)
    bandAt exteriorAt ?_ ?_ ?_ ?_
  · intro K ι j x
    apply mem (J K)
    unfold cornerBudgetRegions
    apply List.mem_append_left
    have h : ι.val ∈ (shift.mesh.cells (J K)).band := by
      rw [← AssemblyGamma.band_at_native l w.val D same K]
      exact ι.property
    exact List.mem_flatMap.mpr ⟨ι.val, Finset.mem_toList.mpr h, mem_corners l _ _ _ j x⟩
  · intro K ι j x
    apply mem (J K)
    unfold cornerBudgetRegions
    apply List.mem_append_right
    apply List.mem_append_left
    have h : ι.val ∈ staticExteriorSupport l v credits (J K) := by
      rw [← support K]
      exact ι.property
    exact List.mem_flatMap.mpr ⟨ι.val, Finset.mem_toList.mpr h, mem_corners l _ _ _ j x⟩
  · intro K j x
    apply mem (J K)
    unfold cornerBudgetRegions
    apply List.mem_append_right
    apply List.mem_append_right
    exact List.mem_append_left _ (mem_corners l _ _ (fun _ => constant 0) j x)
  · intro K i hr hb he j x
    let ι := l.chargeKey i
    have h : ι ∉ (shift.mesh.cells (J K)).resolved ∧
        ι ∉ (shift.mesh.cells (J K)).band ∧
        ι ∉ staticExteriorSupport l v credits (J K) :=
      by
        rw [← AssemblyGamma.resolved_at_native l w.val D same K,
          ← AssemblyGamma.band_at_native l w.val D same K, ← support K]
        exact ⟨hr,hb,he⟩
    apply mem (J K)
    unfold cornerBudgetRegions
    apply List.mem_append_right
    apply List.mem_append_right
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨i,List.mem_finRange i,?_⟩
    rw [if_pos h]
    exact mem_corners l _ _ (fun _ => constant 0) j x

end
end AlpogeBuckmaster.Translation.AssemblyPotential.Packed
