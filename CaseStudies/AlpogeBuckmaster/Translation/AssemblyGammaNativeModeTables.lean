import Translation.TreeGaugeEndpointCodes
import Translation.AssemblyGammaNativeResiduals
import Translation.AssemblyEliminationScalarProgram
import Translation.CellReductionPivotArithmetic
import Translation.TreeGaugeStack
import Auxiliary.RealNodeTables

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open NumericalCertificates RealNode ComplexNode
open Breakdown.CertCell CellCalculus Assembly CellCalculusRecord
open AssemblyCellBlocks AssemblyCellBlocks.Packed TreeCandidate.Program
open AssemblyElimination (matrixTable)
open TreeCandidate.Packed (fieldOffset realVector)
open AssemblyCouplingPacked (Codes Data)
open CellReductionCredit (ScalarMap scalarAt constant)
open CellReductionPivot (binary entry binary_eval entry_eval)
open private realEntry matrixEntry_read vectorEntry_read start staticTable
  from Translation.AssemblyEliminationScalarProgram
open private fields from Translation.AssemblyCellBlockPack
open private flagSet from Translation.AssemblyCellBlocks
open private realEntries from Certificate.AssemblyGammaNativeResiduals
open private realEntries_eval from Translation.AssemblyGammaNativeResiduals
noncomputable section
set_option hygiene false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option maxRecDepth 1800

variable {P : TensorTy} {shift : RowShift.Layout n} {k : ℕ}
variable {p : CellPlan n} {vars : Fin n → ℕ}

def nativeWeight (v : p.Inputs P vars k) (K : Fin n) (ι : p.modes K) : ScalarMap P :=
  let off := fieldOffset 0 (AssemblyCouplingPacked.fields (vars K)
    (Fintype.card (p.modes K)) (v.couplingCodes K).groups k) 5
  (v.coupling K).pipeMaps (TreeCandidate.Packed.realScalar (off + (p.modeIndex K ι).val))

def nativeGram (v : p.Inputs P vars k) (K : Fin n) (ι : p.modes K) :
    Values P (CMat (k+k) (k+k)) :=
  let off := fieldOffset 0 (AssemblyCouplingPacked.fields (vars K)
    (Fintype.card (p.modes K)) (v.couplingCodes K).groups k) 6
  ((v.coupling K).pipeMaps (AssemblyCouplingPacked.gammaMatrices off)).pipeMaps
    (gammaSlice _ _ (p.modeIndex K ι))

def gammaActiveLabels (v : p.Inputs P vars k) (K : Fin n) : Finset Label :=
  AssemblyCouplingPacked.selected (p.cell vars K) (v.couplingCodes K).gammaModes

def nativeLeak (v : p.Inputs P vars k) (K : Fin n) (ι : p.modes K) : Bool :=
  decide ((v.codes K).labelFlags (p.modeIndex K ι) 0 ≠ 0)

def nativeCost (v : p.Inputs P vars k) (K : Fin n) (ι : p.modes K) (i : Fin 13) :
    ScalarMap P :=
  realEntry p v K 13 ((p.modeIndex K ι).val * 13 + i.val)

def scalarVector (x : ScalarMap P) : Values P (Vec 1) :=
  TreeGaugePhysical.stackScalars (fun _ => x)

theorem scalarVector_read (x : ScalarMap P) (w : Tensor P) :
    TreeCandidate.Program.read (scalarVector x) w = fun _ => scalarAt x w := by
  funext o
  have e : vecCoord (o 0) = o := by
    funext j
    exact Fin.cases rfl (fun j => j.elim0) j
  rw [← e, scalarVector, TreeGaugePhysical.stackScalars_read]
  rfl

def nativeMargin (v : p.Inputs P vars k) (K : Fin n) (ι : p.modes K)
    (computed : Values P (CMat (k+k) (k+k))) : Values P (CMat (k+k) (k+k)) :=
  ((nativeGram v K ι).pairMaps computed).pipeMaps (realDifference (k+k))

def nativeRealGram (v : p.Inputs P vars k) (K : Fin n) (ι : p.modes K) :
    Values P (CMat (k+k) (k+k)) :=
  (nativeGram v K ι).pipeMaps (realEntries (k+k))

section
variable (l : FiniteLayout P shift k) (w : Tensor P) (D : CellLayerData k C e m)
  (same : l.toLayout.mesh w = D.mesh) (v : p.Inputs P l.rowCount k) (K : Fin D.mesh.count)
local notation "K'" => K.cast (congrArg CellMesh.count same).symm
local notation "L" => p.axes l w D same
local notation "q" => (AssemblyCouplingPacked.decode (v.couplingLayout l w D same) w).pairing K
local notation "A" => decodeBlocks L (v.blockTables l w D same) (AssemblyRows.cellActuatorModel (l.withCharges w D same)) K
local notation "M" => p.modes K'

theorem nativeActive_eq : gammaActiveLabels v K' = (q).gammaModes :=
  (AssemblyCouplingPacked.gammaModes_eq (v.couplingLayout l w D same) w K).symm

theorem nativeGram_eval (ι : M) :
    (nativeGram v K' ι).eval (.cons w .nil) =
      .cons (matrixTable finSumFinEquiv ((q).gammaGram ι.val)) .nil :=
  gammaReferenceMap_eval (v.couplingLayout l w D same) w K ι

theorem nativeMargin_eval (ι : M) (computed : Values P (CMat (k+k) (k+k)))
    (F : Matrix (Weight k) (Weight k) ℂ)
    (evaluated : computed.eval (.cons w .nil) = .cons (matrixTable finSumFinEquiv F) .nil) :
    (nativeMargin v K' ι computed).eval (.cons w .nil) =
      .cons (realGramTable ((q).gammaGram ι.val - F)) .nil :=
  gammaMarginMap_eval (v.couplingLayout l w D same) w K ι computed F evaluated

theorem nativeRealGram_eval (ι : M) :
    (nativeRealGram v K' ι).eval (.cons w .nil) = .cons (realGramTable ((q).gammaGram ι.val)) .nil := by
  rw [nativeRealGram, TensorMap.pipeMaps_eval, nativeGram_eval l w D same v K ι]
  exact realEntries_eval (((q).gammaGram ι.val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)

theorem nativeWeight_eq (ι : M) : scalarAt (nativeWeight v K' ι) w = (q).gammaWeight ι.val := by
  let c := v.couplingLayout l w D same
  rw [AssemblyCouplingPacked.gammaWeight_eq c w K ι.val ι.property]
  unfold nativeWeight scalarAt
  rw [TensorMap.pipeMaps_eval, readTuple]
  exact vectorEntry_read (TreeCandidate.Program.read (v.coupling K') w) (c.offset K 5) (p.modeIndex K' ι)

theorem nativeCost_eq (ι : M) (i : Fin 13) :
    scalarAt (nativeCost v K' ι i) w = realColumn ((L).cell K) (v.blockTables l w D same K).modeScalars i ι.val := by
  rw [v.blockTables_static l w D same K, realColumn, CellAxes.lookup_of_mem _ _ _ ι.property]
  unfold nativeCost realEntry scalarAt
  rw [TensorMap.pipeMaps_eval, readTuple]
  let a := TreeCandidate.Program.read v.blocks w
  let off := fieldOffset (start p l.rowCount K') (fields (p.cell l.rowCount K')) 13
  change (TreeCandidate.Program.read (TreeCandidate.Packed.realScalar
    (off + ((p.modeIndex K' ι).val * 13 + i.val))) a) (fun u => u.elim0) =
    TreeCandidate.Program.read (TreeCandidate.Packed.realMatrix off) a (pairCoord (p.modeIndex K' ι) i)
  rw [← Nat.add_assoc]
  exact matrixEntry_read a off (p.modeIndex K' ι) i

theorem nativeLeakCost_eq (ι : M) :
    scalarAt (nativeCost v K' ι 2) w = (A).leakStrain ι.val :=
  nativeCost_eq l w D same v K ι 2

theorem nativeStrainCost_eq (ι : M) :
    scalarAt (nativeCost v K' ι 6) w = (A).pairingStrainCost ι.val :=
  nativeCost_eq l w D same v K ι 6

theorem nativeLeak_iff (ι : M) : nativeLeak v K' ι = true ↔ ι.val ∈ (A).leakModes := by
  change _ ↔ ι.val ∈ flagSet ((L).cell K) (v.blockTables l w D same K).labelFlags 0
  rw [v.blockTables_static l w D same K, flagSet, Finset.mem_filter,
    CellAxes.lookup_of_mem _ _ _ ι.property]
  simp only [show ι.val ∈ ((L).cell K).modes from ι.property, true_and, nativeLeak, decide_eq_true_eq]
  rw [show (staticTable p v w K').labelFlags =
    TreeCandidate.Program.read (TreeCandidate.Packed.intMatrix (v.codes K').labelFlags)
      (TreeCandidate.Program.read v.blocks w) from rfl]
  rw [TreeGaugePhysical.intMatrix_read]
  rfl

end
end
end AlpogeBuckmaster.Translation.AssemblyGamma
