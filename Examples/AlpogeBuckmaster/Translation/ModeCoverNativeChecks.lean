import Certificate.ModeCoverNativeChecks
import Translation.ModeCoverCheckedConditions
import Translation.ModeCoverNative
import Translation.ExteriorCoverData
import Translation.CoefficientCoverDomains

namespace AlpogeBuckmaster.Translation.ModeCoverNative

open NumericalCertificates RealNode ComplexNode InstanceData
open Breakdown.CertCell Breakdown.CertCell.TailBand Breakdown.CertCell.CellCalculus
open Breakdown.CellCert.GivenFields
open ModeCover ModeCoverLabels CoefficientEnclosure
open WeightEnclosure.Cumulative (Parameters)
open private withVars from NumericalCertificates.DSL
open private sumPositions from NumericalCertificates.Real
noncomputable section

variable {s : Reduction.Layout n width c e m} {a : Sources s P} {cover : Layout e m}

def ChecksLayout.tableValue (L : ChecksLayout s a cover tableWidth) (w : Tensor P) :=
  PotentialEntry.read L.tableData w

def exteriorValue (a : Sources s P) (w : Tensor P) := PotentialEntry.read a.exteriorData w

theorem packedPlane_eval (project : TensorMap [P] [CVec width]) (w : Tensor P) (p : Plane) :
    (packedPlane project).eval (FarField.planeInput w p) =
      FarField.planeInput (PotentialEntry.read project w) p := by
  simp only [packedPlane, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  change (project.eval (.cons w .nil)).append (scalarArgs [p.1,p.2]) = _
  rw [CellCalculusRecord.projection_tuple]
  rfl

theorem ChecksLayout.radius_eq (L : ChecksLayout s a cover tableWidth) (w : Tensor P) (b : cover.Bucket)
    (chart : ChartParams) :
    Shape.readRadius (L.radius b) w = ((L.table.far b).decode (L.tableValue w) chart).radius := by
  unfold Shape.readRadius ChecksLayout.radius
  rw [TensorMap.pipeMaps_eval,CellCalculusRecord.projection_tuple,ExteriorCoverData.readReal_eval]
  rfl

theorem ChecksLayout.rayBounds_eval (L : ChecksLayout s a cover tableWidth) (w : Tensor P)
    (b : cover.Bucket) (chart : ChartParams) :
    let F := (L.table.far b).decode (L.tableValue w) chart
    (L.rayBounds b).eval (.cons w .nil) = scalarArgs [F.gradient,F.velocity,F.cross] := by
  intro F
  simp only [ChecksLayout.rayBounds, TensorMap.pipeMaps_eval,
    CellCalculusRecord.projection_tuple L.tableData w, TensorMap.pairMaps_eval,
    ExteriorCoverData.readReal_eval]
  rfl

theorem ChecksLayout.inverseSquare_eval (L : ChecksLayout s a cover tableWidth) (w : Tensor P)
    (b : cover.Bucket) (chart : ChartParams) :
    (L.inverseSquare b).eval (.cons w .nil) =
      scalarArgs [((L.table.far b).decode (L.tableValue w) chart).inverseSquare] := by
  rw [ChecksLayout.inverseSquare,TensorMap.pipeMaps_eval,
    CellCalculusRecord.projection_tuple L.tableData w, ExteriorCoverData.readReal_eval]
  rfl

theorem ChecksLayout.cellShiftMap_eval (L : ChecksLayout s a cover tableWidth) (w : Tensor P)
    (K : Fin n) (b : cover.Bucket) (chart : ChartParams)
    (hL : chart.L0 = ExteriorCoverData.realAt (L.tableValue w) L.table.length) (p : Plane) :
    (L.cellShiftMap K b).eval (FarField.planeInput w p) =
      scalarArgs [planeBoundValue chart (L.cellShift K b) (L.tableValue w) p] := by
  rw [ChecksLayout.cellShiftMap, TensorMap.pipeMaps_eval, packedPlane_eval]
  exact packedPlaneBound_eval _ _ _ _ hL _

theorem ChecksLayout.compactShift_eval (L : ChecksLayout s a cover tableWidth) (w : Tensor P)
    (b : cover.Bucket) (chart : ChartParams)
    (hL : chart.L0 = ExteriorCoverData.realAt (L.tableValue w) L.table.length) (p : Plane) :
    (L.compactShift b).eval (FarField.planeInput w p) =
      scalarArgs [((L.table.compact b).decode (L.tableValue w) chart).shift p] := by
  rw [ChecksLayout.compactShift, TensorMap.pipeMaps_eval, packedPlane_eval]
  exact (L.table.compact b).shiftMap_eval _ _ _ hL _

theorem ChecksLayout.exteriorCharges_eval (L : ChecksLayout s a cover tableWidth) (w : Tensor P)
    (p : Plane) :
    L.exteriorCharges.eval (FarField.planeInput w p) =
      ChargedCoverReplay.chargeArgs (ExteriorCoverData.decodeCharges a.exterior L.exterior (exteriorValue a w)) p := by
  rw [ChecksLayout.exteriorCharges, TensorMap.pipeMaps_eval, packedPlane_eval]
  exact ExteriorCoverData.entryValues_eval a.exterior L.exterior _ p

theorem ChecksLayout.geometry_sound (L : ChecksLayout s a cover tableWidth) (w : Tensor P)
    (b : cover.Bucket) (chart : ChartParams) (D : CellLayerData (Parameters s) (Fin c) e m)
    (wall_eq : CellMesh.decodeMesh (Reduction.rowLayout s).rowShift.rows.mesh
      (ModeCoverData.wallsAt (a.reduction.pipeMaps (Reduction.wallInput s)) w) = D.mesh)
    (pass : ChargedCoverReplay.Passes (L.geometryCertificate b) w) :
    let F := (L.table.far b).decode (L.tableValue w) chart
    0 < F.radius ∧ F.shape.MeshFits F.radius D.mesh := by
  intro F
  have h := Shape.geometry_of_witness F.shape (Reduction.rowLayout s).rowShift.rows.mesh
    (a.reduction.pipeMaps (Reduction.wallInput s)) (L.radius b) ⟨w,pass⟩
  change 0 < Shape.readRadius (L.radius b) w ∧
    F.shape.MeshFits (Shape.readRadius (L.radius b) w)
      (CellMesh.decodeMesh (Reduction.rowLayout s).rowShift.rows.mesh
        (ModeCoverData.wallsAt (a.reduction.pipeMaps (Reduction.wallInput s)) w)) at h
  rwa [L.radius_eq w b chart,wall_eq] at h

theorem ChecksLayout.square_of_mem (L : ChecksLayout s a cover tableWidth) (b : cover.Bucket)
    (w : Tensor P) (xs : Tuple Tensor T) (h : (L.squareCheck b).Mem w xs)
    (square : (L.table.far b).shape = .square) : cover.isAxial b = true := by
  by_contra no
  have z := h.1 (fun i => i.elim0)
  simp [withVars, Step.eval, Expr.eval, square, no, Tuple.get, sumPositions] at z

/-- The cell comparison includes closed walls within the open half-plane. -/
theorem ChecksLayout.cellAdmits (L : ChecksLayout s a cover tableWidth) (w : Tensor P)
    (D : CellLayerData (Parameters s) (Fin c) e m)
    (count : D.mesh.count = n)
    (wall_eq : CellMesh.decodeMesh (Reduction.rowLayout s).rowShift.rows.mesh
      (ModeCoverData.wallsAt (a.reduction.pipeMaps (Reduction.wallInput s)) w) = D.mesh)
    (K : Fin D.mesh.count) (b : cover.Bucket) (p : Plane) (hp : p ∈ offRegion D K) (ε : ℝ)
    (he : 0 < ε) :
    (L.guard (.cell (K.cast count) b)).Mem w (FarField.planeTests ε p) := by
  unfold ChecksLayout.guard coverSpatialGuard
  rw [ModeCoverData.cellDomain_mem,
    ← decodedMesh_box_cast D.mesh (Reduction.rowLayout s).rowShift.rows.mesh _ count wall_eq.symm K]
  exact ⟨he,hp⟩

theorem ChecksLayout.rayAdmits (L : ChecksLayout s a cover tableWidth) (w : Tensor P)
    (b : cover.Bucket) (chart : ChartParams) (p : Plane)
    (hp : p ∈ (L.table.far b).shape.region ((L.table.far b).decode (L.tableValue w) chart).radius)
    (ε : ℝ) (he : 0 < ε) :
    (L.guard (.far b)).Mem w (FarField.planeTests ε p) := by
  change (ModeCoverData.rayDomain (L.table.far b).shape (L.radius b)).Mem w
    (FarField.planeTests ε p)
  rw [ModeCoverData.rayDomain_mem, L.radius_eq w b chart]
  exact ⟨he,hp⟩

theorem ChecksLayout.compactAdmits (L : ChecksLayout s a cover tableWidth) (w : Tensor P)
    (D : CellLayerData (Parameters s) (Fin c) e m)
    (wall_eq : CellMesh.decodeMesh (Reduction.rowLayout s).rowShift.rows.mesh
      (ModeCoverData.wallsAt (a.reduction.pipeMaps (Reduction.wallInput s)) w) = D.mesh)
    (b : cover.Bucket) (chart : ChartParams) (p : Plane)
    (hp : p ∈ (L.table.far b).shape.compactRegion ((L.table.far b).decode (L.tableValue w) chart).radius D.mesh)
    (ε : ℝ) (he : 0 < ε) :
    (L.guard (.compact b)).Mem w (FarField.planeTests ε p) := by
  change (ModeCoverData.compactDomain (L.table.far b).shape
    (a.reduction.pipeMaps (Reduction.wallInput s)) (L.radius b)).Mem w (FarField.planeTests ε p)
  rw [ModeCoverData.compactDomain_mem _ _ (Reduction.rowLayout s).rowShift.rows.mesh,
    L.radius_eq w b chart,wall_eq]
  exact ⟨he,hp⟩

end
end AlpogeBuckmaster.Translation.ModeCoverNative
