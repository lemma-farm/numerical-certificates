import Translation.CellReductionBasis
import Translation.CellReductionNativeInstalledCover
import Translation.CellReductionTreeProgram
import Translation.InstanceDataReductionNativeCover
import Translation.PairSurrogateModal

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates Breakdown.CertCell
open CellCalculusRecord (NativePivotBases)
open InstanceData.Reduction (Layout parameters rowLayout)
open InstanceData.Reduction.Native (Sources InputLayout)
noncomputable section
set_option maxRecDepth 2000
set_option maxHeartbeats 1000000

/-- Finite views used by the cell clause of the Appendix B tuple. The pair
program takes its global allowance from the tuple's coercive numbers, and
the tree and credit programs use its closed-pin calculus. -/
structure CellLayout (s : Layout n width c e m) (extra : ℕ) (record : Record s extra)
    (sources : Sources s (Data s extra)) where
  radial : (K : Fin n) → TensorMap [Data s extra]
    [EnergyLeaf.BasisCoefficients (CellCalculusRecord.FiniteLayout.basisDegree (rowLayout s).rowShift K)]
  height : (K : Fin n) → TensorMap [Data s extra]
    [EnergyLeaf.BasisCoefficients (CellCalculusRecord.FiniteLayout.basisDegree (rowLayout s).rowShift K)]
  pivotBasis : NativePivotBases (Data s extra) (rowLayout s).rowShift
  inverse : NativeInverses record
  input : InputLayout s (nativeInstalledSources s extra record sources)
  secants : SecantTable s.weights.bounds.labels
  pairing : PairSurrogate.Native.PackedLayout
    ((nativeInstalledSources s extra record sources).cells.forReduction s (reductionInput s extra))
  creditTests : ℕ
  creditData : ℕ
  credit : CellReductionCredit.StaticProgram
    ((nativeInstalledSources s extra record sources).cells.forReduction s (reductionInput s extra))
    creditTests creditData

namespace CellLayout
variable {s : Layout n width c e m} {extra : ℕ} {record : Record s extra}
  {sources : Sources s (Data s extra)} (z : CellLayout s extra record sources)
local notation "P" => Data s extra

abbrev source (_ : CellLayout s extra record sources) := nativeInstalledSources s extra record sources

abbrev basis := canonicalBasisFields (rowLayout s).rowShift z.radial z.height

abbrev cover := z.input.coverChecks s z.source

def pairLayout : PairSurrogate.Native.PackedLayout (z.source.cells.forReduction s z.source.reduction) :=
  {z.pairing with global := z.input.globalError}

abbrev installed := installedCellCover (s := s) (extra := extra) record z.basis z.pivotBasis z.inverse
  sources z.input z.secants z.cover

def installedPair :=
  join (identityView P) (identityView P) z.installed (PairSurrogate.Native.reductionCertificate s z.source z.pairLayout)

def certificate := withTreeCredit z.input.tree z.input.treeInput z.credit z.installedPair

variable (w : z.certificate.witness)

def pairPass : (PairSurrogate.Native.reductionCertificate s z.source z.pairLayout).witness :=
  lastWitness (identityView P) (identityView P) z.installed (PairSurrogate.Native.reductionCertificate s z.source z.pairLayout)
    (beforeTreeCredit z.input.tree z.input.treeInput z.credit z.installedPair w)

def installedPass : z.installed.witness :=
  firstWitness (identityView P) (identityView P) z.installed (PairSurrogate.Native.reductionCertificate s z.source z.pairLayout)
    (beforeTreeCredit z.input.tree z.input.treeInput z.credit z.installedPair w)

theorem pairPass_val : (z.pairPass w).val = w.val := rfl

theorem installedPass_val : (z.installedPass w).val = w.val := rfl

abbrev rows := coverRows (S := (rowLayout s).rowShift) z.cover.table z.cover.tableData

abbrev programs := installedPrograms (s := s) (extra := extra) record z.rows z.basis

def offsetPass : (withOffset s extra z.programs z.input.reps z.secants z.source z.input.shells z.input.offset).witness :=
  let piv := pivotsFromCover (s := s) (extra := extra) record z.basis z.pivotBasis z.inverse sources z.input
    z.secants z.cover (z.installedPass w)
  let stage := offsetFromPivots (s := s) (extra := extra) record z.rows z.basis z.pivotBasis z.inverse z.input.reps
    z.secants z.source z.input.shells z.input.offset piv
  offsetFromInstalled (s := s) (extra := extra) record z.rows z.basis
    (installedNativePivots record z.pivotBasis z.inverse) z.input.reps z.secants z.source z.input.shells
    z.input.offset stage

theorem offsetPass_val : (z.offsetPass w).val = w.val := rfl

/-- Reuse the installed mesh, leaf and energy-basis tests in the entry
proof. Both basis matrices are read from the views in this layout. -/
def cellProgramPass : (CellReduction.certificate s extra z.programs).witness :=
  let enclosure := enclosureOfOffset s extra z.programs z.input.reps z.secants z.source z.input.shells
    z.input.offset (z.offsetPass w)
  cellsOfEnclosure s extra z.programs z.input.reps z.secants enclosure

theorem cellProgramPass_val : (z.cellProgramPass w).val = w.val := rfl

end CellLayout
end
end AlpogeBuckmaster.Translation.CellReduction
