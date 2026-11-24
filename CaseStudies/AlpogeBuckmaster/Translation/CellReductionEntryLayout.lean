import Translation.CellReductionEntryProgram
import Translation.AssemblyGammaNativeProjection
import Translation.TreeGaugeNativeLayout
import Translation.TreeRowNativeReasonData
import Translation.TreeCandidateDatumKeyViews
import Translation.InstanceDataReductionNativeRows
import Translation.AssemblyRowFunctionalNativeActuatorViews
import Translation.AssemblyRowFunctionalNativeProjection
import Translation.AssemblyRowFunctionalNativeProjectionProgramRegions
import Translation.AssemblyPotentialNativeMomentLayout
import Translation.InstanceDataReductionNativeCompanionsFarProgram

namespace AlpogeBuckmaster.Translation.CellReduction

open NumericalCertificates RealNode ComplexNode
open InstanceData.Reduction (Layout parameters rowLayout)
open InstanceData.Reduction.Native (Sources InputLayout FarFieldView cellLayout)
open AssemblyCellBlocks.Packed (RowProjectionViews PackedRowEnvelopeViews)
open private fullQueries from Translation.TreeGaugeNativeLayout
noncomputable section
set_option maxRecDepth 1800

/-- Additional finite views used by the entry checks of one installed cell
layout. The tree, assembly matrices, and volume bases are read through their
original views, and the pressure queries are shared by every range check. -/
structure EntryLayout (s : Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
    (envelopeDegree : ℕ) where
  gauge : TreeGaugePhysical.NativeLayout v.tree v.keys
  reasonData : ∀ K b, TreeRowNative.ReasonReplayData v.rowPlan gauge K b
  gammaProjection : AssemblyGamma.NativeProjections P (rowLayout s).rowShift (parameters s)
  rank : Fin n → ℕ
  weightFactors : TensorMap [P] [CVec (∑ K, rank K * v.cellPlan.rows K)]
  projection : RowProjectionViews v.cellPlan P
  covered : v.RowTailModes s a
  envelope : PackedRowEnvelopeViews v.cellPlan P (parameters s) envelopeDegree
  moments : AssemblyPotential.PotentialMomentLayout (a.cells.forReduction s a.reduction) v.assembly
  creditLabel : Fin (a.cells.forReduction s a.reduction).patchCount → ℤ × ℤ
  farField : FarFieldView s a

namespace EntryLayout

variable {s : Layout n width c e m} {a : Sources s P} {v : InputLayout s a}
    (l : EntryLayout s a v envelopeDegree)

/-- Use the same embedding, key addresses, wall maps, and pressure bases in
the entry and row-range programs. -/
def query :=
  fullQueries l.gauge (TreeCandidate.Static.datumKeyColumn (cellLayout s a)) v.treeInput

end EntryLayout
end
end AlpogeBuckmaster.Translation.CellReduction
