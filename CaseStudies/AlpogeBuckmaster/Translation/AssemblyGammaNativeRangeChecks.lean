import Translation.AssemblyGammaNativeRangePlan
import Translation.AssemblyGammaNativeRangeComplete
import Translation.AssemblyEntryChecksNativeDirections

namespace AlpogeBuckmaster.Translation.AssemblyGamma

open NumericalCertificates Breakdown.CertCell Assembly TreeCandidate.Program
open TreeGaugePhysical
open CellCalculusRecord (FiniteLayout)
noncomputable section
set_option hygiene false
set_option maxRecDepth 2400
set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.FiniteLayout.withCharges

variable {shift : RowShift.Layout n} {l : FiniteLayout P shift k}
    (p : TreeCandidate.Static.Plan l) (tree : Values P p.Data) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (keys : p.KeyValues) (z : TreeRowNative.Plan p) (sources : TreeRowNative.Sources z P)
    (q : Queries P l.embeddingCount terms p.keys)

set_option maxHeartbeats 1200000 in
/-- The checked dictionary queries identify the finite range with the row
matrix for the same tree plan. -/
theorem nativeRangeFromPlan_matches
    (unique : Function.Injective keys.dictionary) (matchesQueries : q.Matches w keys.dictionary)
    (address : ∀ K, AssemblyEntryChecksNative.DirectionAddresses l w D same p q keys K) :
    (nativeRangeFromPlan p tree w D same keys z sources q).Matches w := by
  intro K x j
  exact nativeRangeOn_paper w D same z tree w keys sources q unique matchesQueries K (address K) x j

end
end AlpogeBuckmaster.Translation.AssemblyGamma
