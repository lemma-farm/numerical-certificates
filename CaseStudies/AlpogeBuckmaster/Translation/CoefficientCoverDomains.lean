import Certificate.CoefficientCoverPrograms
import Translation.CoefficientCoverTables
import Translation.ModeCoverData

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure

open NumericalCertificates RealNode ComplexNode
open Breakdown.CertCell Breakdown.CertCell.TailBand Breakdown.CellCert.GivenFields
open ModeCover (Plane scalarArgs args_positive)
open TensorMap (pipeMaps_eval pairMaps_eval)
open private keep coordinates weakSide from Certificate.ModeCoverData
open private weakSide_eval from Translation.ModeCoverData
open private point clearance cellClearance_eval clearance_nonneg from Translation.CellCover
open private readColumn_eval from Translation.CoefficientCoverTables
noncomputable section

/-- Transport cell addresses along the decoded mesh's count. -/
def CoverTableLayout.reindex (a : CoverTableLayout width n layout) (count : n' = n) :
    CoverTableLayout width n' layout where
  length := a.length
  cell K := a.cell (Fin.cast count K)
  far := a.far
  compact := a.compact
  floor := a.floor
  resolvedFloor := a.resolvedFloor
  resolved K := a.resolved (Fin.cast count K)

def CoverRow.ofIndex {D : CellLayerData k C e m} {layout : ModeCoverLabels.Layout e m}
    (count : D.mesh.count = n) : CoverIndex D layout → CoverRow n layout
  | .inl i => .cell (Fin.cast count i.val.1) i.val.2
  | .inr (.inl b) => .far b
  | .inr (.inr b) => .compact b

theorem CoverRow.ofIndex_bucket {D : CellLayerData k C e m} {layout : ModeCoverLabels.Layout e m}
    (count : D.mesh.count = n) (i : CoverIndex D layout) :
    (ofIndex count i).bucket = CoverData.bucket i := by
  rcases i with i | b | b <;> rfl

theorem CoverRow.ofIndex_piece {D : CellLayerData k C e m} {layout : ModeCoverLabels.Layout e m}
    (a : CoverTableLayout width n layout) (count : D.mesh.count = n) (i : CoverIndex D layout) :
    (ofIndex count i).piece a = (a.reindex count).piecesAt i := by
  rcases i with i | b | b <;> rfl

/-- The row in the packed wall table uses the same endpoints as the decoded mesh. -/
theorem decodedMesh_box_cast (mesh : CellMesh) (layout : CellMesh.Layout n)
    (walls : Tensor (CellMesh.Data n)) (count : mesh.count = n)
    (hMesh : mesh = CellMesh.decodeMesh layout walls) (K : Fin mesh.count) :
    mesh.box K = CellMesh.decodeBox walls (Fin.cast count K) := by
  subst mesh
  rfl

theorem decodedMesh_resolved_cast (mesh : CellMesh) (layout : CellMesh.Layout n)
    (walls : Tensor (CellMesh.Data n)) (count : mesh.count = n)
    (hMesh : mesh = CellMesh.decodeMesh layout walls) (K : Fin mesh.count) :
    mesh.resolved K = (layout.cells (Fin.cast count K)).resolved := by
  subst mesh
  rfl

theorem decodedMesh_band_cast (mesh : CellMesh) (layout : CellMesh.Layout n)
    (walls : Tensor (CellMesh.Data n)) (count : mesh.count = n)
    (hMesh : mesh = CellMesh.decodeMesh layout walls) (K : Fin mesh.count) :
    mesh.band K = (layout.cells (Fin.cast count K)).band := by
  subst mesh
  rfl

theorem coverSpatialGuard_mem {layout : ModeCoverLabels.Layout e m}
    (walls : TensorMap [P] [CellMesh.Data n])
    (tables : TensorMap [P] [CVec width]) (a : CoverTableLayout width n layout)
    (wallLayout : CellMesh.Layout n) (parent : Tensor P) (tableData : Tensor (CVec width))
    (hTables : tables.eval (.cons parent .nil) = .cons tableData .nil)
    (D : CellLayerData k C e m) (count : D.mesh.count = n)
    (hMesh : D.mesh = CellMesh.decodeMesh wallLayout (ModeCoverData.wallsAt walls parent))
    (chart : ChartParams) (i : CoverIndex D layout) (ε : ℝ) (p : Plane) :
    (coverSpatialGuard walls tables a (CoverRow.ofIndex count i)).Mem parent (FarField.planeTests ε p) ↔
      0 < ε ∧ p ∈ ((a.reindex count).decode (D := D) tableData chart).region i := by
  let A := (a.reindex count).decode (D := D) tableData chart
  have radius (b : layout.Bucket) :
      ModeCover.Shape.readRadius (tables.pipeMaps (ExteriorCoverData.readReal (a.far b).radius))
        parent = (A.far b).radius := by
    unfold ModeCover.Shape.readRadius
    rw [pipeMaps_eval,hTables,readColumn_eval]
    rfl
  change (coverSpatialGuard walls tables a (CoverRow.ofIndex count i)).Mem parent
    (FarField.planeTests ε p) ↔ 0 < ε ∧ p ∈ A.region i
  rcases i with i | b | b
  · change (ModeCoverData.cellDomain walls (Fin.cast count i.val.1)).Mem parent
      (FarField.planeTests ε p) ↔ 0 < ε ∧ p ∈ (D.mesh.box i.val.1).rect ∩ halfPlane
    rw [ModeCoverData.cellDomain_mem, decodedMesh_box_cast _ _ _ count hMesh]
  · change (ModeCoverData.rayDomain (a.far b).shape
      (tables.pipeMaps (ExteriorCoverData.readReal (a.far b).radius))).Mem parent
      (FarField.planeTests ε p) ↔ 0 < ε ∧ p ∈ (A.far b).shape.region (A.far b).radius
    rw [ModeCoverData.rayDomain_mem, radius b]
    rfl
  · change (ModeCoverData.compactDomain (a.far b).shape walls
      (tables.pipeMaps (ExteriorCoverData.readReal (a.far b).radius))).Mem parent
      (FarField.planeTests ε p) ↔ 0 < ε ∧ p ∈ (A.far b).shape.compactRegion (A.far b).radius D.mesh
    rw [ModeCoverData.compactDomain_mem _ _ wallLayout, radius b, ← hMesh]
    rfl

/-- Resolved tests admit the entire closed cell and every positive slack. -/
theorem resolvedSpatialGuard_mem (walls : TensorMap [P] [CellMesh.Data n])
    (parent : Tensor P) (K : Fin n) (ε : ℝ) (p : Plane) :
    (resolvedSpatialGuard walls K).Mem parent (FarField.planeTests ε p) ↔
      0 < ε ∧ p ∈ (CellMesh.decodeBox (ModeCoverData.wallsAt walls parent) K).rect := by
  unfold resolvedSpatialGuard Region.Mem
  rw [pairMaps_eval,pipeMaps_eval,pairMaps_eval,pipeMaps_eval,pipeMaps_eval]
  rw [show (keep P).eval (.cons parent (FarField.planeTests ε p)) =
    .cons parent .nil from rfl,
    show (coordinates P).eval (.cons parent (FarField.planeTests ε p)) =
      scalarArgs [p.1,p.2] from rfl]
  rw [FarField.singleton_eq (walls.eval (.cons parent .nil))]
  let data := ModeCoverData.wallsAt walls parent
  have margin : (CellCover.cellClearance K).eval (point data p.1 p.2) =
      scalarArgs [clearance data p.1 p.2 K] := by
    rw [FarField.singleton_eq ((CellCover.cellClearance K).eval _)]
    exact congrArg (fun f : Tensor R0 => (.cons f .nil : Tuple Tensor [R0]))
      (funext (cellClearance_eval data p.1 p.2 K))
  change allPositive [[],[]] ((scalarArgs [ε]).append
    ((weakSide false).eval ((CellCover.cellClearance K).eval (point data p.1 p.2)))) ↔ _
  rw [margin, weakSide_eval]
  let values := [ε, if 0 ≤ clearance data p.1 p.2 K then (1 : ℝ) else 0]
  change allPositive (ModeCover.scalarShapes values) (scalarArgs values) ↔ _
  rw [args_positive]
  change (∀ x ∈ values, 0 < x) ↔ 0 < ε ∧ p ∈ (CellMesh.decodeBox data K).rect
  dsimp only [values]
  by_cases h : 0 ≤ clearance data p.1 p.2 K
  · have hp : p ∈ (CellMesh.decodeBox data K).rect := (clearance_nonneg data p.1 p.2 K).1 h
    simp [h, hp]
  · simp [h, show p ∉ (CellMesh.decodeBox data K).rect from
      fun hp => h ((clearance_nonneg data p.1 p.2 K).2 hp)]

/-- Transport admission of a resolved point to the mesh used by the paper. -/
theorem resolvedSpatialGuard_decoded_mem (walls : TensorMap [P] [CellMesh.Data n])
    (wallLayout : CellMesh.Layout n) (parent : Tensor P) (D : CellLayerData k C e m)
    (count : D.mesh.count = n)
    (hMesh : D.mesh = CellMesh.decodeMesh wallLayout (ModeCoverData.wallsAt walls parent))
    (K : Fin D.mesh.count) (ε : ℝ) (p : Plane) :
    (resolvedSpatialGuard walls (Fin.cast count K)).Mem parent (FarField.planeTests ε p) ↔
      0 < ε ∧ p ∈ (D.mesh.box K).rect := by
  rw [resolvedSpatialGuard_mem, decodedMesh_box_cast _ _ _ count hMesh]

end
end AlpogeBuckmaster.Translation.CoefficientEnclosure
