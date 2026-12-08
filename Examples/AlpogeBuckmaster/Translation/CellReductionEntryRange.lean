import Translation.CellReductionEntryLayout
import Translation.InstanceDataReductionNativeRowsBaseSchedule
import Translation.TreeGaugeNativeDictionary
import Translation.TreeGaugeNativePressure
import Translation.AssemblyEntryChecksNativeDirections
import Translation.AssemblyGammaNativeRangeChecks
import Translation.AssemblyGammaNativeRangeInstalled

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates
open InstanceData.Reduction (Layout)
open InstanceData.Reduction.Native (Sources InputLayout cellLayout)
open Breakdown.CertCell Assembly
open TreeCandidate.Program
open TreeCandidate.Static (datumKeyColumn)
open CellCalculusRecord (FiniteLayout)
open private fullQueries fullAddress from Translation.TreeGaugeNativeLayout
open private datumAddress_links from Translation.TreeGaugeNativeDictionary
open private embeddingAddress from Translation.AssemblyGammaNativeRangeInputs
open private nativePaperRow_read paperNativeIndex from Translation.AssemblyGammaNativeRangeLink
noncomputable section
set_option hygiene false
set_option maxRecDepth 2400
set_option maxHeartbeats 1600000
set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.FiniteLayout.withCharges

private theorem directionAddresses {shift : RowShift.Layout n} {l : FiniteLayout P shift k}
    {p : TreeCandidate.Static.Plan l} {q : TreeCandidate.Static.KeyTable P shift p.keys}
    (g : TreeGaugePhysical.NativeLayout p q) (tree : Values P p.Data)
    (w : (g.withDictionary tree).witness)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w.val = D.mesh)
    (K : Fin D.mesh.count) :
    AssemblyEntryChecksNative.DirectionAddresses l w.val D same p
      (fullQueries g (datumKeyColumn l) tree) (q.values l w.val p D same) K := by
  intro x
  dsimp only [AssemblyEntryChecksNative.DirectionAddresses, fullQueries,
    TreeGaugePhysical.BasisSources.queriesUsing]
  unfold embeddingAddress
  rw [nativePaperRow_read]
  rcases x with ((b | port) | pin)
  · simpa only [fullAddress, Equiv.symm_apply_apply, paperNativeIndex,
      Equiv.sumCongr_apply, Sum.map_inl] using! datumAddress_links g tree w D same K b
  · simp only [fullAddress, Equiv.symm_apply_apply, paperNativeIndex,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
    exact ⟨rfl, rfl⟩
  · simp only [fullAddress, Equiv.symm_apply_apply, paperNativeIndex, Equiv.sumCongr_apply, Sum.map_inr]
    exact ⟨rfl, rfl⟩

namespace EntryLayout

variable {s : Layout n width c e m} {a : Sources s P} {v : InputLayout s a}
    (l : EntryLayout s a v envelopeDegree)
variable (w : (v.baseRowCertificate s a l.gauge).witness)
local notation "D₀" => v.layerSource s a w.val
local notation "same" => v.sameMesh s a w.val
local notation "keys" => v.keyValues s a w.val

theorem rangeReplay :
    Function.Injective (keys).dictionary ∧ l.query.Matches w.val (keys).dictionary ∧
      ∀ K, AssemblyEntryChecksNative.DirectionAddresses (cellLayout s a) w.val D₀ same
        v.tree l.query keys K := by
  let test := v.baseGaugePass s a l.gauge w
  refine ⟨l.gauge.dictionary_unique v.treeInput test D₀ same, ?_, ?_⟩
  · exact l.gauge.basis.queries_match (cellLayout s a) v.treeInput (fullAddress l.gauge)
      w.val D₀ same (fun r hr ε positive =>
        TreeCandidate.Program.witness_mem _ test r
          (List.mem_append_left _ (List.mem_append_right _ hr)) (fun _ => 0) ε positive)
  · exact directionAddresses l.gauge v.treeInput test D₀ same

theorem nativeRangeMatches :
    (v.nativeRange s a w.val l.query).Matches w.val := by
  obtain ⟨uniq, queryPass, addresses⟩ := l.rangeReplay w
  simpa only [InputLayout.nativeRange] using!
    (AssemblyGamma.nativeRangeFromPlan_matches v.tree v.treeInput w.val D₀ same keys
      v.rowPlan v.rowSources l.query uniq queryPass addresses)

end EntryLayout
end
end AlpogeBuckmaster.Translation.CellReduction
