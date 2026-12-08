import Translation.AssemblyRowFunctionalNativeBandLayout
import Translation.AssemblyRowFunctionalNativeRegions

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates
open TreeCandidate.Program (Values read witness_mem)
open Breakdown.CertCell Breakdown.CertCell.Assembly Breakdown.CertCell.CellCalculus
open AssemblyCellBlocks AssemblyRows
open AssemblyRows.NativeBand (SlotViews bandRegionsFor bandCrossChecks_of_slots)
open AssemblyEntryChecksNative (vanish vanish_sound)
open private bandSlotFor codeLabel from Translation.AssemblyRowFunctionalNativeRegions

noncomputable section
set_option hygiene false
set_option maxHeartbeats 2300000
set_option maxRecDepth 2400

variable {n width c e m : ℕ} {P : TensorTy}
variable (s : Reduction.Layout n width c e m) (a : Sources s P)
    (v : InputLayout s a) (w : Tensor P)

private theorem bandSlot_checked
    {degree : Fin n → ℕ} (rowView : Values P (RowFamily.Data (rowLayout s).rowShift.rows))
    (check : (TreeCandidate.Program.certificate (v.bandRegions s a rowView degree)).witness)
    (K : Fin n) (i : Fin (v.cellPlan.rows K))
    (ι : ((rowLayout s).rowShift.rows.mesh.cells K).band) (j : Fin 12) :
    TreeGauge.EntriesVanish (read ((v.bandSlots s a check.val rowView degree).residual K i ι j) check.val) := by
  let test := bandSlotFor s a v rowView degree K i ι.val j (codeLabel s a v K i)
  have link : (v.bandSlots s a check.val rowView degree).residual K i ι j = test :=
    congrArg (bandSlotFor s a v rowView degree K i ι.val j) (v.rowCodeLabel_read s a check.val K i)
  have mem : vanish test ∈ v.bandRegions s a rowView degree := by
    unfold InputLayout.bandRegions bandRegionsFor
    apply List.mem_flatMap.mpr ⟨K, List.mem_finRange K, ?_⟩
    apply List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
    apply List.mem_flatMap.mpr ⟨ι, by simp, ?_⟩
    exact List.mem_map_of_mem (List.mem_finRange j)
  have value := vanish_sound test check.val (fun ε hε => witness_mem _ check _ mem (fun _ : Fin 0 => 0) ε hε)
  exact (congrArg (fun r => TreeGauge.EntriesVanish (read r check.val)) link).mpr value

/-- Each fixed band query checks the original assembled coefficients at its
selected row and harmonic. -/
def InputLayout.nativeBandChecks
    (check : (TreeCandidate.Program.certificate (v.nativeBandRegions s a)).witness) :=
  let w₀ := check.val
  let linked := v.bandSlots_linked s a w₀ (rowFamilyInput s a) (rowFamilyInput_at s a w₀)
    (degree := staticCrossDegree s) (v.staticCrossBounds_onNativeLayer s a w₀ _)
  bandCrossChecks_of_slots linked (bandSlot_checked s a v (rowFamilyInput s a) check)

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
