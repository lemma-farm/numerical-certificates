import Translation.CellReductionEntryLayout
import Translation.AssemblyEntryChecksNativeStaticCells
import Translation.AssemblyGammaNativeSchedule
import Translation.AssemblyEliminationNativeSchedule
import Translation.AssemblyRowFunctionalNativeMatrixSchedule
import Translation.AssemblyRowFunctionalNativeRegions
import Translation.AssemblyRowFunctionalNativeActuatorReduction
import Translation.AssemblyRowFunctionalNativeActuatorSchedule
import Translation.AssemblyRowFunctionalNativeBudgetSchedule
import Translation.InstanceDataReductionNativeCompanionsSchedule
import Translation.InstanceDataReductionNativeRowsBaseSchedule
import Translation.TreeRowNativeReplayProgram

namespace AlpogeBuckmaster.Translation.CellReduction.EntryLayout

open NumericalCertificates RealNode ComplexNode
open InstanceData.Reduction (Layout parameters rowLayout)
open InstanceData.Reduction.Native
open CellCalculusRecord (NativePivotBases)
open CellCalculusRecord.FiniteLayout (basisDegree)
open EnergyLeaf (BasisCoefficients)
open WeightEnclosure.Cumulative (SecantLayout)
open AssemblyCellBlocks.Packed
open AssemblyRows (staticRowBudgetCertificate rowPiMap)
open AssemblyRows.NativeProgram (PackedActuatorLayout)
noncomputable section
set_option quotPrecheck false
set_option hygiene false

variable {n width c e m envelopeDegree : ℕ} {P : TensorTy}
variable {s : Layout n width c e m} {a : Sources s P} {v : InputLayout s a}
    (l : EntryLayout s a v envelopeDegree)

local notation "cellLayout₀" => a.cells.forReduction s a.reduction
local notation "shift" => (rowLayout s).rowShift

/-- The cell-block entry certificate takes its axes and original matrix views
from the native cell and tree layouts. -/
def entries :=
  AssemblyEntryChecksNative.certificate
    (AssemblyEntryChecksNative.staticCells cellLayout₀ v.cellPlan v.assembly
      v.tree v.treeInput l.query (rowFamilyInput s a) l.rank l.weightFactors)

variable (radial height : ∀ K : Fin n, TensorMap [P] [BasisCoefficients (basisDegree shift K)])
    (faces : NativePivotBases P shift)

def reasonCheck :=
  TreeRowNative.Plan.reasonCertificate (identityView P) v.treeInput v.rowSources faces l.reasonData

/-- All row replays share the installed volume/face bases and the range
layout. The row matrices, test polynomials and budget values are read from
the native cell and reduction blocks. -/
def rowChecks : SharedRows P :=
  [⟨_, v.rowShapeCertificate s a⟩,
   ⟨_, TreeCandidate.Program.certificate (v.nativeBandRegions s a)⟩,
   ⟨_, TreeCandidate.Program.certificate
     (v.rowTailRegions s a l.projection l.covered (v.nativeRowTailCross s a))⟩,
   ⟨_, v.rowMapCertificate s a radial height faces (staticCrossDegree s) l.query⟩,
   ⟨_, (PackedActuatorLayout.onReduction s a v.assembly l.envelope).certificate
     (shift).rows.azimuthOrder⟩,
   ⟨_, staticRowBudgetCertificate cellLayout₀ v.assembly s.model (rowModelInput s a)
      rowPiMap (staticCrossDegree s)⟩,
   ⟨_, v.baseRowCertificate s a l.gauge⟩,
   ⟨_, v.gammaCertificate s a l.gammaProjection radial height l.query⟩,
   ⟨_, l.reasonCheck faces⟩]

def baseRowPass (w : (l.rowChecks radial height faces).certificate.witness) :
    (v.baseRowCertificate s a l.gauge).witness :=
  ⟨w.val, (l.rowChecks radial height faces).pass w
    ⟨_, v.baseRowCertificate s a l.gauge⟩ (by simp [rowChecks])⟩

def gammaPass (w : (l.rowChecks radial height faces).certificate.witness) :
    (v.gammaCertificate s a l.gammaProjection radial height l.query).witness :=
  ⟨w.val, (l.rowChecks radial height faces).pass w
    ⟨_, v.gammaCertificate s a l.gammaProjection radial height l.query⟩ (by simp [rowChecks])⟩

def reasonPass (w : (l.rowChecks radial height faces).certificate.witness) :
    (l.reasonCheck faces).witness :=
  ⟨w.val, (l.rowChecks radial height faces).pass w
    ⟨_, l.reasonCheck faces⟩ (by simp [rowChecks])⟩

/-- Compile the four entry branches on the same candidate tensor. Additional
companion programs are the finite row, pairing and potential certificates. -/
def programs (secants : SecantLayout) (otherCompanions : SharedRows P) : EntryPrograms P where
  companionTests := _
  entryTests := _
  rowTests := _
  eliminationTests := _
  companions := withCompanionChecks s a v l.farField secants (potentialCompanionRows s a otherCompanions)
  entries := l.entries
  rows := (l.rowChecks radial height faces).certificate
  elimination := v.eliminationProgram s a l.query radial height

end
end AlpogeBuckmaster.Translation.CellReduction.EntryLayout
