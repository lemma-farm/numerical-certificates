import Translation.AssemblyGammaNativePinBand
import Translation.AssemblyGammaNativeCertificate

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates RealNode AssemblyGamma
open AssemblyGamma.NativeCertificate (Tested vanish static)
open CellCalculusRecord (projection_tuple)
open private packedPinColumn from Translation.AssemblyGammaNativePinChecks
open private validPinBand from Translation.AssemblyGammaNativePinBand
noncomputable section

variable (s : Reduction.Layout n width c e m) (a : Sources s P)
local notation "L" => a.cells.forReduction s a.reduction
private abbrev pinLayouts := (LinkedPotentials.potentialLayout s.base.base).pinCells

private def pinBulkRegion (testWidth : ℕ) (K : Fin n) (i : Fin (parameters s))
    (ι : (L).pairLabels) (u v : Fin 3) : Region P (NativeCertificate.Tests testWidth) :=
  vanish (pinBulkMap L (pinLayouts s i) (pinSource s a) K ι i u v)

/-- Flat list of bulk pin coefficient comparisons. -/
def InputLayout.pinBulkRegions (_v : InputLayout s a) (testWidth : ℕ) : List (Region P (NativeCertificate.Tests testWidth)) :=
  (List.finRange n).flatMap fun K => (List.finRange (parameters s)).flatMap fun i =>
    (L).pairLabels.attach.toList.flatMap fun ι => (List.finRange 3).flatMap fun u =>
      (List.finRange 3).map fun v => pinBulkRegion s a testWidth K i ι u v

theorem InputLayout.pinBulkChecks_of_tested (v : InputLayout s a) (w : Tensor P) (testWidth : ℕ)
    (check : ∀ r ∈ v.pinBulkRegions s a testWidth, Tested r w) : v.pinBulkChecks s a w := by
  intro K i ι u j
  have mem : pinBulkRegion s a testWidth K i ι u j ∈ v.pinBulkRegions s a testWidth :=
    List.mem_flatMap.mpr ⟨K,List.mem_finRange K,List.mem_flatMap.mpr ⟨i,List.mem_finRange i,
      List.mem_flatMap.mpr ⟨ι,Finset.mem_toList.mpr (Finset.mem_attach _ _),
        List.mem_flatMap.mpr ⟨u,List.mem_finRange u,List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩⟩⟩⟩
  exact NativeCertificate.vanish_sound _ w (check _ mem)

private def pinBandLabelRegion (testWidth : ℕ) : Region P (NativeCertificate.Tests testWidth) :=
  ⟨[[]], static (pinBandFlag P (decide (validPinBand L (pinLayouts s) ProfileKey.azimuthOrder)))⟩

private def pinBandColumnRegion (testWidth : ℕ) (K : Fin n) (i : Fin (parameters s))
    (ι : (L).pairLabels) (u v : Fin 3) : Region P (NativeCertificate.Tests testWidth) :=
  vanish (packedPinColumn L K ι i u v)

private def bandLabels (K : Fin n) : List (L).pairLabels :=
  (L).pairLabels.attach.toList.filter (fun ι => decide (ι.val ∈ ((rowLayout s).rowShift.mesh.cells K).band))

/-- Flat band tests include the static signed harmonics and the actual
profile columns on the selected band. -/
def InputLayout.pinBandRegions (_v : InputLayout s a) (testWidth : ℕ) : List (Region P (NativeCertificate.Tests testWidth)) :=
  pinBandLabelRegion s a testWidth ::
    (List.finRange n).flatMap fun K => (List.finRange (parameters s)).flatMap fun i =>
      (bandLabels s a K).flatMap fun ι => (List.finRange 3).flatMap fun u =>
        (List.finRange 3).map fun v => pinBandColumnRegion s a testWidth K i ι u v

theorem InputLayout.pinBandChecks_of_tested (v : InputLayout s a) (w : Tensor P) (testWidth : ℕ)
    (check : ∀ r ∈ v.pinBandRegions s a testWidth, Tested r w) : v.pinBandChecks s a w := by
  constructor
  · intro K i ι hb u j
    have mode : ι ∈ bandLabels s a K := by
      apply List.mem_filter.mpr
      exact ⟨Finset.mem_toList.mpr (Finset.mem_attach _ _), decide_eq_true hb⟩
    have mem : pinBandColumnRegion s a testWidth K i ι u j ∈ v.pinBandRegions s a testWidth :=
      List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨K,List.mem_finRange K,
        List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_flatMap.mpr ⟨ι,mode,
          List.mem_flatMap.mpr ⟨u,List.mem_finRange u,List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩⟩⟩⟩)
    exact NativeCertificate.vanish_sound _ w (check _ mem)
  · have tested := check (pinBandLabelRegion s a testWidth) (List.mem_cons_self)
      (fun _ => 1) 0 (fun _ => zero_lt_one)
    unfold pinBandLabelRegion Region.Mem static at tested
    rw [TensorMap.pipeMaps_eval] at tested
    let flag := pinBandFlag P (decide (validPinBand L (pinLayouts s) ProfileKey.azimuthOrder))
    change allPositive [[]] (flag.eval (.cons w .nil)) at tested
    rw [projection_tuple flag w] at tested
    exact tested.1 (fun o => o.elim0)

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
