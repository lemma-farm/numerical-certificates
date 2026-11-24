import Translation.AssemblyGammaNativeRangeAxes

namespace AlpogeBuckmaster.Translation.AssemblyGamma

open NumericalCertificates RealNode TreeCandidate.Program
open Breakdown.CertCell Assembly CellCalculus AssemblyElimination
open ComplexNode (CMat)
open TreeGaugePhysical (Queries)
open CellCalculusRecord (FiniteLayout)
noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.FiniteLayout.withCharges

variable {shift : RowShift.Layout n} {l : FiniteLayout P shift k}
    (p : TreeCandidate.Static.Plan l) (tree : Values P p.Data) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) (keys : p.KeyValues)

local notation "idx" => TreeRowNative.nativeCell l w D same
local notation "plan" => p.realize w D same keys
local notation "codes" => p.codes w D same keys
local notation "raw" => TreeCandidate.Packed.tables plan codes (read tree w)
local notation "tree₀" => TreeCandidate.decode plan raw

variable (z : TreeRowNative.Plan p) (sources : TreeRowNative.Sources z P)
    (q : Queries P l.embeddingCount terms p.keys)
local notation "row₀" => TreeRowConditions.decodeRows plan raw (z.decode w D same sources w keys raw)

set_option maxHeartbeats 700000 in
def nativeRangeFromPlan : EntryRange row₀ P where
  rowCount K := l.rowCount (idx K)
  width K := rangeWidth (l.rowCount (idx K)) p.slaved p.gaugeClasses (nativeLabelCount shift (idx K))
  rows := nativePaperRow (l := l) w D same
  columns := nativeRangeColumns p tree w D same keys
  matrix K := nativeRangeOn z tree q (idx K)

end
end AlpogeBuckmaster.Translation.AssemblyGamma
