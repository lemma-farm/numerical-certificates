import Translation.ModeCoverReductionPieces
import Translation.ModeCoverNativeSamples
import Translation.CoefficientCoverReplay
import Translation.WeightEnclosureReductionMajorants

namespace AlpogeBuckmaster.Translation.ModeCoverNative

open NumericalCertificates RealNode ComplexNode InstanceData
open Breakdown Breakdown.CertCell Breakdown.CertCell.TailBand Breakdown.CertCell.Instance Breakdown.CellLayerSystem
open ModeCover ModeCoverLabels CoefficientEnclosure
open WeightEnclosure WeightEnclosure.Cumulative
open scoped ContDiff
noncomputable section

variable {s : Reduction.Layout n width c e m} {a : Sources s P} {cover : ModeCoverLabels.Layout e m}

abbrev ChecksLayout.PiecePass (L : ChecksLayout s a cover tableWidth) (w : Tensor P)
    (reps : Finset ModeCoverLabels.Label) (row : CoverRow n cover) :=
  ∀ ι, cover.representative row.bucket = some ι →
    ModeCoverPieceReplay.LabelPasses w cover ι (harmonicTable cover)
      (ModeCoverPieceReplay.packedSources s a.reduction (harmonicTable cover).label (harmonicCatalog s reps))
      (ModeCoverPieceReplay.packedBounds L.tableData L.table.length (row.piece L.table))
      (L.guard row)

set_option maxHeartbeats 1100000 in
def packedLocalPieces (L : ChecksLayout s a cover tableWidth)
    (p : EnclosurePrograms (Reduction.Data s) (Parameters s) e m)
    (reps : Finset ModeCoverLabels.Label) (v : (certificate s p reps).witness) (w : Tensor P)
    (hParent : v.val = a.data w) (D : CellLayerData (Parameters s) (Fin c) e m) (count : D.mesh.count = n)
    (B : ReductionEntries (Parameters s))
    (row : CoverRow n cover) (Z : Set Plane)
    (admit : ∀ p ∈ Z, ∀ ε > 0, (L.guard row).Mem w (FarField.planeTests ε p))
    (hL : (decodeWeights s.weights.weights (Reduction.weightData s v.val)).chart.L0 =
      ExteriorCoverData.realAt (L.tableValue w) L.table.length)
    (pass : L.PiecePass w reps row) :
    let V := reductionCoverModel s v.val reps D count B
    let chart := (decodeWeights s.weights.weights (Reduction.weightData s v.val)).chart
    LocalPieces w V cover row.bucket Z ((row.piece L.table).decode (L.tableValue w) chart) := by
  intro V chart
  have hproject : a.reduction.eval (.cons w .nil) = .cons v.val .nil := by
    rw [hParent]
    exact CellCalculusRecord.projection_tuple a.reduction w
  have sources := ModeCoverPieceReplay.reductionSources_links s p reps v D count B cover a.reduction w hproject
  exact ModeCoverPieceReplay.localPieces_packed w V cover row.bucket _ sources L.tableData L.table.length
    (row.piece L.table) (L.tableValue w) chart (CellCalculusRecord.projection_tuple L.tableData w)
    hL (L.guard row) Z admit pass

set_option maxHeartbeats 1100000 in
/-- The sample comparison takes its nonnegative speed bounds from the same
packed enclosure's velocity estimate. -/
def packedLowerSamples_of_enclosure (L : ChecksLayout s a cover tableWidth)
    (p : EnclosurePrograms (Reduction.Data s) (Parameters s) e m)
    (reps : Finset ModeCoverLabels.Label) (v : (certificate s p reps).witness) (w : Tensor P)
    (hParent : v.val = a.data w) (D : CellLayerData (Parameters s) (Fin c) e m) (count : D.mesh.count = n)
    (B : ReductionEntries (Parameters s)) (N : CoerciveNumbers)
    (read : PresentsEnclosure p v.val (Reduction.decodedData s v.val reps D count B)
      (ReductionAdjoint.numbers s.base (Reduction.root s v.val) N))
    (cls : cover.Bucket → Fin c) (row : CoverRow n cover) (Z : Set Plane)
    (admit : ∀ p ∈ Z, ∀ ε > 0, (L.guard row).Mem w (FarField.planeTests ε p))
    (hL : (decodeWeights s.weights.weights (Reduction.weightData s v.val)).chart.L0 =
      ExteriorCoverData.realAt (L.tableValue w) L.table.length)
    (smoothD : ∀ i, let W := decodeWeights s.weights.weights (Reduction.weightData s v.val)
      ContDiff ℝ 2 ((W.strainWeight i).eval W.chart))
    (smoothZ : ∀ i, let W := decodeWeights s.weights.weights (Reduction.weightData s v.val)
      ContDiff ℝ 2 ((W.vorticityWeight i).eval W.chart)) :
    let V := reductionCoverModel s v.val reps D count B
    let chart := (decodeWeights s.weights.weights (Reduction.weightData s v.val)).chart
    let pieces := cover.pieceBounds row.bucket (cls row.bucket) ((row.piece L.table).decode (L.tableValue w) chart)
    LowerSamples w V Z pieces (L.coefficients cls row) (L.guard row) := by
  intro V chart pieces
  have enclosing := enclosure_of_reduction s p reps v D count N B read
  have valid := validWeights s (baseWitness s p v)
  have same : V = Reduction.decodedData s v.val reps D count B := weightBoundsRetained s p reps v D count B
  have speed (q : Parameter V) (y : Plane) :
      (∀ i, 0 ≤ ((V.pieces q).epsP i).speed (planePoint y)) ∧
      (∀ i, 0 ≤ ((V.pieces q).muP i).speed (planePoint y)) := by
    have full : q.val ∈ (Reduction.decodedData s v.val reps D count B).cert.params := same ▸ q.property
    have h := enclosing q.val full
    change (∀ i, 0 ≤ ((V.pieces q.val).epsP i).speed (planePoint y)) ∧
      (∀ i, 0 ≤ ((V.pieces q.val).muP i).speed (planePoint y))
    rw [congrArg CellLayerData.pieces same]
    exact ⟨fun i => (norm_nonneg _).trans (h.epsSpeed_ge i 0 0 (planePoint y)),
      fun i => (norm_nonneg _).trans (h.muSpeed_ge i 0 0 (planePoint y))⟩
  exact packedLowerSamples L w (baseWitness s p v) hParent reps D count B cls row Z admit hL valid.chart_valid.L0_pos valid
    (fun _ _ => (smoothD (cls row.bucket)).contDiffAt)
    (fun _ _ => (smoothZ (cls row.bucket)).contDiffAt) (fun q y _ => speed q y)

end
end AlpogeBuckmaster.Translation.ModeCoverNative
