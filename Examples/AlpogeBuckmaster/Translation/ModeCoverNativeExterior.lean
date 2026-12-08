import Translation.ModeCoverNativeChecks
import Translation.ExteriorCoverBounds

namespace AlpogeBuckmaster.Translation.ModeCoverNative

open NumericalCertificates RealNode ComplexNode InstanceData
open Breakdown.CertCell Breakdown.CertCell.TailBand
open Breakdown.CellCert.GivenFields
open ModeCover ModeCoverLabels CoefficientEnclosure
open WeightEnclosure.Cumulative (Parameters)
noncomputable section

variable {s : Reduction.Layout n width c e m} {a : Sources s P} {cover : Layout e m}

def ChecksLayout.farEntry (L : ChecksLayout s a cover tableWidth) (w : Tensor P)
    (chart : ChartParams) (b : cover.Bucket) := (L.table.far b).decode (L.tableValue w) chart

def ChecksLayout.compactEntry (L : ChecksLayout s a cover tableWidth) (w : Tensor P)
    (chart : ChartParams) (b : cover.Bucket) := (L.table.compact b).decode (L.tableValue w) chart

def ChecksLayout.exteriorCharge (L : ChecksLayout s a cover tableWidth) (w : Tensor P) :=
  ExteriorCoverData.decodeCharges a.exterior L.exterior (exteriorValue a w)

abbrev rayRegion (F : FarEntry e m) := F.shape.region F.radius
abbrev compactRegion (F : FarEntry e m) (D : CellLayerData k C e m) :=
  F.shape.compactRegion F.radius D.mesh

abbrev Checked (c : Certificate P Q) (w : Tensor P) := ChargedCoverReplay.Passes c w

structure ExteriorPasses (L : ChecksLayout s a cover tableWidth) (w : Tensor P)
    (cls : cover.Bucket → Fin c) : Prop where
  geometry : ∀ b, Checked (L.geometryCertificate b) w
  budget : ∀ b, Checked (L.budgetCertificate b) w
  ray : ∀ b, Checked (L.rayCertificate cls b) w
  compact : ∀ b, Checked (L.compactCertificate cls b) w
  charges : ExteriorCoverData.ChargePasses a.exterior L.exterior (exteriorValue a w)

set_option maxHeartbeats 1000000 in
theorem exterior_of_passes (L : ChecksLayout s a cover tableWidth) (w : Tensor P)
    (D : CellLayerData (Parameters s) (Fin c) e m) (chart : ChartParams)
    (cls : cover.Bucket → Fin c) (links : LabelLinks D cover cls)
    (wall_eq : CellMesh.decodeMesh (Reduction.rowLayout s).rowShift.rows.mesh
      (ModeCoverData.wallsAt (a.reduction.pipeMaps (Reduction.wallInput s)) w) = D.mesh)
    (far_mesh_eq : FarField.meshOf a.exterior (exteriorValue a w) = D.mesh)
    (charges_eq : D.charges none = FarField.exteriorCharges a.exterior (exteriorValue a w))
    (far : Assembly.FarFieldConditions D (FarField.decode a.exterior (exteriorValue a w)))
    (hL : chart.L0 = ExteriorCoverData.realAt (L.tableValue w) L.table.length)
    (square : ∀ b, (L.table.far b).shape = .square → cover.isAxial b = true)
    (rayPieces : ∀ b, LocalPieces w D cover b (rayRegion (L.farEntry w chart b)) (L.farEntry w chart b).pieces)
    (compactPieces : ∀ b, LocalPieces w D cover b (compactRegion (L.farEntry w chart b) D)
      (L.compactEntry w chart b).pieces)
    (raySamples : ∀ b, LowerSamples w D (rayRegion (L.farEntry w chart b))
      (cover.pieceBounds b (cls b) (L.farEntry w chart b).pieces)
      (L.coefficients cls (.far b)) (L.guard (.far b)))
    (compactSamples : ∀ b, LowerSamples w D (compactRegion (L.farEntry w chart b) D)
      (cover.pieceBounds b (cls b) (L.compactEntry w chart b).pieces)
      (L.coefficients cls (.compact b)) (L.guard (.compact b)))
    (pass : ExteriorPasses L w cls) :
    let X := decodeExterior D cover cls L.table chart (L.tableValue w) (L.exteriorCharge w)
    Assembly.IsExteriorCover D X ∧ Real.sqrt (7/2) ≤ X.charges.stretchConst := by
  intro X
  have geometry := fun b => L.geometry_sound w b chart D wall_eq (pass.geometry b)
  let F := L.farEntry w chart
  let C := L.compactEntry w chart
  let E := L.exteriorCharge w
  have sub (b : cover.Bucket) : rayRegion (F b) ⊆ D.mesh.exterior ∩ halfPlane :=
    Shape.region_subset_exterior (geometry b).2 (geometry b).1
  have length : ∀ p ∈ D.mesh.exterior ∩ halfPlane,
      0 < (FarField.exteriorCharges a.exterior (exteriorValue a w)).length (0,0) p := by
    intro p hp
    rw [←charges_eq]
    exact far.length_pos (0,0) p hp
  have coverage : E.Covers (D.charges none) Set.univ (D.mesh.exterior ∩ halfPlane) := by
    rw [charges_eq]
    exact ExteriorCoverData.covers_of_passes a.exterior L.exterior _ _ _ length pass.charges
  have rayCover (b : cover.Bucket) : E.Covers (D.charges none) (cover.modes b) (rayRegion (F b)) :=
    ⟨coverage.1,fun ι _ p hp => coverage.2 ι (Set.mem_univ ι) p (sub b hp)⟩
  have compactCover (b : cover.Bucket) : E.Covers (D.charges none) (cover.modes b) (compactRegion (F b) D) :=
    ⟨coverage.1,fun ι _ p hp => coverage.2 ι (Set.mem_univ ι) p hp.1⟩
  have rayValid (b : cover.Bucket) (q : Parameter D) :=
    farCondition_of_passes w D cover b cls (F b) E links (rayPieces b) (geometry b).1
      (square b) (rayCover b) (L.coefficients cls (.far b)) L.exteriorCharges
      (L.inverseSquare b) (L.rayBounds b) (L.guard (.far b)) (raySamples b)
      (fun p _ => L.exteriorCharges_eval w p) (L.inverseSquare_eval w b chart)
      (L.rayBounds_eval w b chart) (pass.budget b) (pass.ray b) q
  have pointValid (b : cover.Bucket) (q : Parameter D) :=
    pointCondition_of_passes w D cover b cls ((C b).withCharges E) (D.charges none)
      (compactRegion (F b) D) links (compactPieces b) (fun _ hp => hp.1.2)
      ((F b).shape.compactRegion_measurable _ _) (compactCover b)
      (L.coefficients cls (.compact b)) L.exteriorCharges (L.compactShift b) (L.guard (.compact b))
      (compactSamples b) (fun p _ => L.exteriorCharges_eval w p)
      (fun p _ => L.compactShift_eval w b chart hL p) (pass.compact b) q
  have projection : ExteriorChargeProjection (exteriorValue a w) E (D.charges none) := by
    rw [charges_eq]
    exact ExteriorCoverData.projection a.exterior L.exterior _
  refine ⟨exteriorCover_sound_of_conditions (exteriorValue a w) D cover cls F C E sub
    rayValid pointValid (ExteriorCoverData.realAt (exteriorValue a w) L.exterior.cap) coverage
    (ExteriorCoverData.penalty_of_passes a.exterior L.exterior _ pass.charges) ?_ projection, ?_⟩
  · intro ι p hp
    rw [charges_eq]
    apply ExteriorCoverData.modeBound_of_passes _ _ _ pass.charges
    rwa [far_mesh_eq]
  · exact ExteriorCoverData.stretch_le_of_checks a.exterior L.exterior _ pass.charges

end
end AlpogeBuckmaster.Translation.ModeCoverNative
