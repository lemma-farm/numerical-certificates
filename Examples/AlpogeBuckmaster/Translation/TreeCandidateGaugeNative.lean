import Translation.TreeCandidateGaugeProgram
import Translation.TreeCandidateGather

namespace AlpogeBuckmaster.Translation.TreeCandidateGaugeProgram
open NumericalCertificates RealNode Breakdown.CertCell
open Breakdown.CellCert.CellCoordinates TreeCandidate.Program
open TreeCandidate
open TreeGauge (CellVariable KernelTables)
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
  {P : TensorTy} {s : TreeCandidate.Layout R} {c : Packed.Codes s}

/-- Use the actual packed embedding to source every transport row. -/
def withPackedRows (l : Layout P s c) : Layout P s c :=
  { l with rowVec := fun K => l.tree.pipeMaps (Packed.rowVectorMap s c K (l.variableRow K)) }

private theorem readPipe (f : Values P A) (g : Values A B) (w : Tensor P) :
    Program.read (f.pipeMaps g) w = Program.read g (Program.read f w) := by
  unfold Program.read
  rw [TensorMap.pipeMaps_eval, readTuple f w]
  rfl

theorem packedRows_at (l : Layout P s c) (w : Tensor P)
    (rows : TreeRowConditions.RowLayout s (Packed.tables s c (Program.read l.tree w)))
    (K : Fin D.mesh.count) (a : CellVariable R K) (j : Fin s.slaved) :
    Program.read ((withPackedRows l).rowVec K) w (pairCoord (l.variableRow K a) j) =
      (TreeRowConditions.decodeRows s (Packed.tables s c (Program.read l.tree w)) rows).rowVec K a j := by
  change Program.read (l.tree.pipeMaps (Packed.rowVectorMap s c K (l.variableRow K))) w
    (pairCoord (l.variableRow K a) j) = _
  rw [readPipe]
  exact Packed.rowVectorMap_at s c (Program.read l.tree w) rows K (l.variableRow K) a j

/-- The finite variables and their key addresses determine the canonical
direction matrices and the retained-row mask. -/
def nativeKernelTables (l : Layout P s c) (w : Tensor P)
    (address : ∀ K, Fin (l.variableCount K) → Fin s.keys) :
    KernelTables (treeAt (withPackedRows l) w) s.rows l.variableCount s.slaved :=
  TreeGauge.kernelTables c.gauge (kernelLayout (withPackedRows l) w) address
    (fun K => Program.read (l.cell K) w) (fun K => Program.read ((withPackedRows l).rowVec K) w)

set_option maxHeartbeats 500000 in
theorem keyConditions_on_packedRows (l : Layout P s c) (w : (certificate (withPackedRows l)).witness)
    (rows : TreeRowConditions.RowLayout s (Packed.tables s c (Program.read l.tree w.val)))
    (address : ∀ K, Fin (l.variableCount K) → Fin s.keys)
    (unique : Function.Injective s.dictionary)
    (key : ∀ K a, s.dictionary (address K (l.variableRow K a)) = TreeGauge.rowKey R ⟨K,a⟩)
    (cell : ∀ K a b, Program.read (l.cell K) w.val (pairCoord (s.cellRow K a) (s.cellRow K b)) =
      R.cellForm K a b)
    (links : Projections (withPackedRows l) w.val (nativeKernelTables l w.val address)) :
    let T := treeAt (withPackedRows l) w.val
    let W := TreeRowConditions.decodeRows s (Packed.tables s c (Program.read l.tree w.val)) rows
    T.GaugeKeyConditions ∧ T.RealKeyConditions ∧ T.GaugeRowTransport W.rowVec := by
  intro T W
  have code := TreeCandidate.gauge_matches s (Packed.tables s c (Program.read l.tree w.val))
  let e := kernelLayout (withPackedRows l) w.val
  let cellData := fun K => Program.read (l.cell K) w.val
  let rowData := fun K => Program.read ((withPackedRows l).rowVec K) w.val
  have matched : (nativeKernelTables l w.val address).Matches e W.rowVec :=
    TreeGauge.kernelTables_matches (T := treeAt (withPackedRows l) w.val) c.gauge e address
      s.dictionary code unique key cellData rowData W.rowVec
      (fun K a b => cell K a b) (fun K a j => packedRows_at l w.val rows K a j)
  exact keyConditions_of_witness (withPackedRows l) w _ links W.rowVec matched

end
end AlpogeBuckmaster.Translation.TreeCandidateGaugeProgram
