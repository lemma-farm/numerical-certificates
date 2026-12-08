import Translation.AssemblyRowFunctionalNativeCoreLayout
import Translation.AssemblyRowFunctionalNativeRowSource
import Translation.AssemblyRowFunctionalNativeBandChecks
import Translation.AssemblyRowFunctionalNativeBandRaw
import Translation.AssemblyRowFunctionalNativeBandViews
import Translation.TreeGaugeEndpointCodes

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates
open ComplexNode (CVec)
open TreeCandidate.Program (Values read)
open Breakdown.CertCell Breakdown.CertCell.Assembly Breakdown.CertCell.CellCalculus
open AssemblyCellBlocks AssemblyRows
open AssemblyCellBlocks.Packed (CellPlan)
open AssemblyRows.NativeBand (SlotViews modelCoefficientTerm rowCoefficientTerm packedBandSlot)
open private padTransport from Translation.AssemblyRowFunctionalNativeBandViews

noncomputable section
set_option hygiene false
set_option maxHeartbeats 2400000
set_option maxRecDepth 2400
set_option allowUnsafeReducibility true in
attribute [local reducible] InputLayout.inputs

variable {n width c e m : ℕ} {P : TensorTy}
variable (s : Reduction.Layout n width c e m) (a : Sources s P)
    (v : InputLayout s a) (w : Tensor P)

local notation "I" => v.inputs s a w
local notation "B" => entries s a v.shells v.offset w
local notation "D₀" => replayData s a w v.reps B
local notation "same" => cellMesh s a w v.reps B
local notation "l" => CellCalculusRecord.FiniteLayout.forReduction s a.reduction a.cells
local notation "L" => CellPlan.axes l w D₀ same v.cellPlan
local notation "Q" => CellCalculusRecord.FiniteLayout.withCharges l w D₀ same
local notation "R₀" => CellCalculusRecord.FiniteLayout.decodeWithPins l w D₀ same
local notation "A" => decodeAssembly L (v.assembly.blockTables l w D₀ same) (cellActuatorModel Q)

private def bandTables : Tables L :=
  v.assembly.blockTables l w D₀ same

private def bandBlockInput : Values P (CVec (AssemblyCellBlocks.Packed.width L)) :=
  Eq.mp (congrArg (fun width => Values P (CVec width))
    (v.cellPlan.width_axes l w D₀ same).symm) v.assembly.blocks

private def bandBlockCodes (K : Fin (I).D.mesh.count) : AssemblyCellBlocks.Packed.Codes ((L).cell K) :=
  v.assembly.codes (K.cast (congrArg CellMesh.count same).symm)

private theorem bandModelInput_read :
    read (rowModelInput s a) w = polynomialData s (a.data w) :=
  rowModelInput_at s a w

/-- The band compiler reads the same three coefficient stores as the common input decoder. -/
def InputLayout.bandSlots (rowView : Values P (RowFamily.Data (rowLayout s).rowShift.rows))
    (degree : Fin (I).D.mesh.count → ℕ) : SlotViews A P degree (fun K => ((L).cell K).degree) where
  stored K i ι j := packedBandSlot L (bandBlockInput s a v w) K i ι.1 j
  velocity K i ι j := modelCoefficientTerm s.model (rowModelInput s a) K .velocity
    (((A).blocks K).rowLabel i - ι.1) j.val (degree K)
  vorticity K i ι j := modelCoefficientTerm s.model (rowModelInput s a) K .vorticity
    (((A).blocks K).rowLabel i - ι.1) j.val (degree K)
  test K i j := rowCoefficientTerm (rowLayout s).rowShift.rows rowView K
    (((A).blocks K).rowLabel i) (((A).blocks K).rowTest i) j (degree K)

theorem InputLayout.bandSlots_linked {degree : Fin (I).D.mesh.count → ℕ}
    (rowView : Values P (RowFamily.Data (rowLayout s).rowShift.rows))
    (rowView_eq : read rowView w = RowShift.rowData (rowLayout s).rowShift (rowData s (a.data w)))
    (bounds : CrossDegreeBounds A degree) :
    SlotViews.Linked (D := Q) (R := R₀) («A» := A) (v.bandSlots s a w rowView degree) w bounds
      (bandFields L (bandTables s a v w)) := by
  constructor
  · intro K i ι j
    exact NativeBand.packedBandSlot_read L (bandBlockCodes s a v w)
      (bandBlockInput s a v w) w K i ι.val j
  · intro K i ι j
    let label := ((A).blocks K).rowLabel i - ι.val
    have poly : InstanceModel.polynomial s.model (read (rowModelInput s a) w) K .velocity label j.val =
        (I).D.model.velocity.comp K label j := by
      rw [bandModelInput_read] <;> rfl
    have bound := bounds.velocity K i ι.val (Finset.mem_union_left _ ι.2) j
    have g : (InstanceModel.polynomial s.model (read (rowModelInput s a) w) K .velocity label j.val).deg ≤ degree K :=
      poly.symm ▸ bound
    exact (NativeBand.modelCoefficientTerm_read s.model (rowModelInput s a) w K .velocity label j.val _ g).trans
      (padTransport poly g bound)
  · intro K i ι j
    let label := ((A).blocks K).rowLabel i - ι.val
    have poly : InstanceModel.polynomial s.model (read (rowModelInput s a) w) K .vorticity label j.val =
        (I).D.model.vorticity.comp K label j := by
      rw [bandModelInput_read] <;> rfl
    have bound := bounds.vorticity K i ι.val (Finset.mem_union_left _ ι.2) j
    have g : (InstanceModel.polynomial s.model (read (rowModelInput s a) w) K .vorticity label j.val).deg ≤ degree K :=
      poly.symm ▸ bound
    exact (NativeBand.modelCoefficientTerm_read s.model (rowModelInput s a) w K .vorticity label j.val _ g).trans
      (padTransport poly g bound)
  · intro K i j
    let label := ((A).blocks K).rowLabel i
    let test := ((A).blocks K).rowTest i
    have poly :
        (RowFamily.decodeRows (rowLayout s).rowShift.rows (read rowView w)).testField K label test j =
        rowTestPoly (I).D K ((A).blocks K) i j := by
      rw [rowView_eq] <;> rfl
    have bound := bounds.test K i j
    have g : ((RowFamily.decodeRows (rowLayout s).rowShift.rows
        (read rowView w)).testField K label test j).deg ≤ degree K := poly.symm ▸ bound
    exact (NativeBand.rowCoefficientTerm_read (rowLayout s).rowShift.rows
      rowView w K label test j _ g).trans (padTransport poly g bound)

theorem InputLayout.rowCodeLabel_read (K : Fin n) (i : Fin (v.cellPlan.rows K)) :
    ((A).blocks K).rowLabel i = ((v.assembly.codes K).rowLabels i 0, (v.assembly.codes K).rowLabels i 1) := by
  change (TreeCandidate.Program.read (TreeCandidate.Packed.intMatrix (v.assembly.codes K).rowLabels)
        (read (bandBlockInput s a v w) w) (pairCoord i 0),
      TreeCandidate.Program.read (TreeCandidate.Packed.intMatrix (v.assembly.codes K).rowLabels)
        (read (bandBlockInput s a v w) w) (pairCoord i 1)) = _
  let h := TreeGaugePhysical.intMatrix_read (v.assembly.codes K).rowLabels
    (read (bandBlockInput s a v w) w)
  exact congrArg₂ Prod.mk (congrFun h (pairCoord i 0)) (congrFun h (pairCoord i 1))

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
