import Translation.CellReductionCoverCertificate
import Translation.CellReductionNativeEnclosure
import Translation.ModeCoverReductionPieces

namespace AlpogeBuckmaster.Translation.ModeCoverNative

open NumericalCertificates RealNode ComplexNode InstanceData
open Breakdown Breakdown.CertCell Breakdown.CellLayerSystem CoefficientEnclosure ModeCover
open WeightEnclosure WeightEnclosure.Cumulative
noncomputable section

variable {s : Reduction.Layout n width c e m} {a : Sources s P} {cover : ModeCoverLabels.Layout e m}

set_option maxHeartbeats 1200000 in
/-- Decode the native cover on the same replayed layer as the inputs. -/
def ChecksLayout.nativeCoverData (L : ChecksLayout s a cover tableWidth)
    (reps : Finset ModeCoverLabels.Label) (parent : Tensor P)
    (B : ReductionEntries (Parameters s)) :
    CoverData (Reduction.Native.replayData s a parent reps B) cover :=
  let raw := a.data parent
  let D := Reduction.Native.decodedData s a parent reps B.offset
  let count := Reduction.Native.mesh_count s a parent reps B.offset
  let chart := (decodeWeights s.weights.weights (Reduction.weightData s raw)).chart
  let d := Reduction.Native.replayData s a parent reps B
  let hd : d.mesh.count = n := congrArg (fun mesh : Breakdown.CertCell.CellMesh => mesh.count)
    (Reduction.decodedMesh_eq s raw reps D count B)
  (L.table.reindex hd).decode (D := d) (PotentialEntry.read L.tableData parent) chart

def ChecksLayout.nativeCoefficientEntry (L : ChecksLayout s a cover tableWidth)
    (reps : Finset ModeCoverLabels.Label) (parent : Tensor P)
    (B : ReductionEntries (Parameters s)) : CoefficientEntry (Fin c) e m :=
  (L.nativeCoverData reps parent B).decode (LabelAlignment.classes s.weights.weights cover)

theorem coverEntry_model_congr (a : CoverTableLayout tableWidth n cover)
    (table : Tensor (CVec tableWidth)) (chart : Breakdown.CellCert.GivenFields.ChartParams)
    {D V : CellLayerData k C e m} (same : V = D)
    (hc : V.mesh.count = n) (hd : D.mesh.count = n) (cls : cover.Bucket → C) :
    ((a.reindex hc).decode (D := V) table chart).decode cls =
      ((a.reindex hd).decode (D := D) table chart).decode cls := by
  subst D
  rfl

set_option maxHeartbeats 1200000 in
/-- The joined cover witness supplies the piece replays for precisely its own
decoded regions and piece tables. -/
def ChecksLayout.localPieces_of_cover (L : ChecksLayout s a cover tableWidth)
    (p : EnclosurePrograms (Reduction.Data s) (Parameters s) e m)
    (reps : Finset ModeCoverLabels.Label) (u : (certificate s p reps).witness)
    (D : CellLayerData (Parameters s) (Fin c) e m) (count : D.mesh.count = n)
    (B : ReductionEntries (Parameters s)) (v : (L.coverCertificate reps).witness)
    (hParent : u.val = a.data v.val) :
    let V := reductionCoverModel s u.val reps D count B
    let chart := (decodeWeights s.weights.weights (Reduction.weightData s u.val)).chart
    let A := (L.table.reindex (reductionCoverCount s u.val reps D count B)).decode (D := V)
      (PotentialEntry.read L.tableData v.val) chart
    ∀ i, LocalPieces v.val V cover (CoverData.bucket i) (A.region i) (A.pieces i) := by
  intro V chart A i
  let table := PotentialEntry.read L.tableData v.val
  have hProject : a.reduction.eval (.cons v.val .nil) = .cons u.val .nil := by
    rw [hParent]
    exact CellCalculusRecord.projection_tuple a.reduction v.val
  have hTable : L.tableData.eval (.cons v.val .nil) = .cons table .nil :=
    CellCalculusRecord.projection_tuple L.tableData v.val
  have hLength : chart.L0 = (table (vecCoord L.table.length)).re :=
    coverLength_eq_of_check s a.reduction L.tableData L.table.length v.val u.val table
      hProject hTable (L.length_of_cover reps v)
  let hc : V.mesh.count = n := reductionCoverCount s u.val reps D count B
  let row := CoverRow.ofIndex hc i
  let walls := a.reduction.pipeMaps (Reduction.wallInput s)
  let wallLayout := (Reduction.rowLayout s).rowShift.rows.mesh
  have mesh : V.mesh = CellMesh.decodeMesh wallLayout (ModeCoverData.wallsAt walls v.val) :=
    reductionCoverMesh s u.val reps D count B v.val a.reduction hProject
  have admit : ∀ y ∈ A.region i, ∀ ε > 0, (L.guard row).Mem v.val (FarField.planeTests ε y) :=
    fun y hy ε hε => (coverSpatialGuard_mem walls L.tableData L.table wallLayout v.val table
      hTable V hc mesh chart i ε y).2 ⟨hε,hy⟩
  let src := ModeCoverPieceReplay.packedSources s a.reduction (harmonicTable cover).label
    (harmonicCatalog s reps)
  have links : ModeCoverPieceReplay.SourceLinks v.val V (harmonicTable cover) src :=
    ModeCoverPieceReplay.reductionSources_links s p reps u D count B cover a.reduction v.val hProject
  have pieces := ModeCoverPieceReplay.localPieces_packed v.val V cover row.bucket src links
    L.tableData L.table.length (row.piece L.table) table chart hTable hLength (L.guard row)
    (A.region i) admit (L.piecePass reps v row)
  rw [CoverRow.ofIndex_bucket hc i, CoverRow.ofIndex_piece L.table hc i,
    (L.table.reindex hc).piecesAt_decode table chart i] at pieces
  exact pieces

end
end AlpogeBuckmaster.Translation.ModeCoverNative

namespace AlpogeBuckmaster.Translation.CellReduction

open NumericalCertificates RealNode InstanceData ModeCoverNative
open Breakdown.CertCell
open InstanceData.Reduction (Layout parameters)
open WeightEnclosure.Cumulative (Parameters)
noncomputable section

/-- The cell and enclosure witness remains the parent tensor of every cover
row, including the label, length and piece tests. -/
def withContinuum (s : Layout n width c e m) (extra : ℕ)
    (a : Programs (Data s extra) n (parameters s)) (reps : Finset ModeCoverLabels.Label)
    (k : SecantTable s.weights.bounds.labels)
    {src : InstanceData.Reduction.Native.Sources s (Data s extra)}
    {cover : ModeCoverLabels.Layout e m}
    (L : ChecksLayout s (nativeSources s extra src) cover tableWidth) :=
  join (identityView (Data s extra)) (identityView (Data s extra))
    (withEnclosure s extra a reps k) (L.coverCertificate reps)

def enclosureOfContinuum (s : Layout n width c e m) (extra : ℕ)
    (a : Programs (Data s extra) n (parameters s)) (reps : Finset ModeCoverLabels.Label)
    (k : SecantTable s.weights.bounds.labels)
    {src : InstanceData.Reduction.Native.Sources s (Data s extra)}
    {cover : ModeCoverLabels.Layout e m}
    (L : ChecksLayout s (nativeSources s extra src) cover tableWidth)
    (w : (withContinuum s extra a reps k L).witness) : (withEnclosure s extra a reps k).witness :=
  firstWitness _ _ _ _ w

def coverOfContinuum (s : Layout n width c e m) (extra : ℕ)
    (a : Programs (Data s extra) n (parameters s)) (reps : Finset ModeCoverLabels.Label)
    (k : SecantTable s.weights.bounds.labels)
    {src : InstanceData.Reduction.Native.Sources s (Data s extra)}
    {cover : ModeCoverLabels.Layout e m}
    (L : ChecksLayout s (nativeSources s extra src) cover tableWidth)
    (w : (withContinuum s extra a reps k L).witness) : (L.coverCertificate reps).witness :=
  lastWitness _ _ _ _ w

end
end AlpogeBuckmaster.Translation.CellReduction
