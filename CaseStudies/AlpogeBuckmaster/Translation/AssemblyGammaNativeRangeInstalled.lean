import Translation.AssemblyGammaNativeRangePlan

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates Breakdown.CertCell
open AssemblyGamma
open TreeGaugePhysical (Queries)
noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.FiniteLayout.withCharges
set_option hygiene false

variable (s : Reduction.Layout n width c e m) (a : Sources s P)
    (v : InputLayout s a) (w : Tensor P)
local notation "layout₀" => a.cells.forReduction s a.reduction
local notation "B" => entries s a v.shells v.offset w
local notation "D" => replayData s a w v.reps B
local notation "same" => cellMesh s a w v.reps B
local notation "keys" => v.keys.values layout₀ w v.tree D same

local notation "shift" => (rowLayout s).rowShift

abbrev InputLayout.rangeCell (K : Fin (D).mesh.count) :=
  TreeRowNative.nativeCell layout₀ w D same K

abbrev InputLayout.rangeWidth (K : Fin (D).mesh.count) : ℕ :=
  AssemblyGamma.rangeWidth ((layout₀).rowCount (v.rangeCell s a w K)) v.tree.slaved v.tree.gaugeClasses
    (nativeLabelCount shift (v.rangeCell s a w K))

variable (q : Queries P (layout₀).embeddingCount terms v.tree.keys)

abbrev InputLayout.rangeMap (K : Fin n) := nativeInputRange s a v q K

abbrev InputLayout.nativeRange :=
  nativeRangeFromPlan v.tree v.treeInput w D same keys v.rowPlan v.rowSources q

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
