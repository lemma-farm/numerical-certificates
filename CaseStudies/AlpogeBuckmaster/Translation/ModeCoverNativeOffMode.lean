import Translation.ModeCoverNativeChecks
import Translation.CellCalculusRecordPins

namespace AlpogeBuckmaster.Translation.ModeCoverNative

open NumericalCertificates RealNode ComplexNode InstanceData
open Breakdown.CertCell Breakdown.CertCell.TailBand Breakdown.CertCell.CellCalculus
open Breakdown.CellCert.GivenFields
open ModeCover ModeCoverLabels CoefficientEnclosure
open WeightEnclosure.Cumulative (Parameters)
noncomputable section

variable {s : Reduction.Layout n width c e m} {a : Sources s P} {cover : Layout e m}

private theorem box_cast_eq (A B : CellMesh) (h : A = B) (K : Fin B.count) :
    A.box (K.cast (congrArg CellMesh.count h).symm) = B.box K := by subst B; rfl

private theorem entryCharges_toPaper {M : CellMesh} (F : CellCalculusRecord.Fields k M)
    (D : CellLayerData k C e m) (same : M = D.mesh) (K : Fin D.mesh.count) (ι : Label) :
    (F.toPaper D same).entryCharges K ι = F.entryCharges (K.cast (congrArg CellMesh.count same).symm) ι := by
  subst M
  rfl

private abbrev cellsOf (s : Reduction.Layout n width c e m) (a : Sources s P) :=
  a.cells.forReduction s a.reduction

set_option maxHeartbeats 1000000 in
theorem offMode_of_passes (L : ChecksLayout s a cover tableWidth) (w : Tensor P)
    (D : CellLayerData (Parameters s) (Fin c) e m) (chart : ChartParams)
    (same : (cellsOf s a).toLayout.mesh w = D.mesh)
    (count : ((cellsOf s a).withCharges w D same).mesh.count = n)
    (mesh : IsCellMesh D.mesh)
    (cls : cover.Bucket → Fin c)
    (links : LabelLinks ((cellsOf s a).withCharges w D same) cover cls)
    (hL : chart.L0 = ExteriorCoverData.realAt (L.tableValue w) L.table.length)
    (named : ∀ j, a.cells.chargeKey j ∈ cover.exceptions)
    (ccheck : (cellsOf s a).charges w |>.Checks ((cellsOf s a).toLayout.mesh w).resolved)
    (pieces : let Q := (cellsOf s a).withCharges w D same
      ∀ K b, (∃ ι ∉ Q.mesh.resolved K, cover.classify ι = b) →
      LocalPieces w Q cover b (offRegion Q K)
        (L.table.cell (K.cast count) b |>.decode (L.tableValue w) chart))
    (samples : let Q := (cellsOf s a).withCharges w D same
      ∀ K b, (∃ ι ∉ Q.mesh.resolved K, cover.classify ι = b) →
      let K' := K.cast count
      LowerSamples w Q (offRegion Q K)
        (cover.pieceBounds b (cls b) ((L.table.cell K' b).decode (L.tableValue w) chart))
        (L.coefficients cls (.cell K' b)) (L.guard (.cell K' b)))
    (pass : ∀ K b, (∃ ι ∉ D.mesh.resolved K, cover.classify ι = b) →
      ChargedCoverReplay.Passes (L.cellCertificate cls (K.cast (congrArg CellMesh.count same).symm) b) w) :
    let Q := (cellsOf s a).withCharges w D same
    let R := (cellsOf s a).decodeWithPins w D same
    Assembly.IsOffModeCover Q R
      (decodeOff Q cover cls L.table L.cellShift (cellsOf s a) chart (L.tableValue w) count w) := by
  intro Q R
  let l := cellsOf s a
  let A := cellEntry Q cover L.table L.cellShift l chart (L.tableValue w) count w
  change Assembly.IsOffModeCover Q R (offCover Q cover cls A)
  apply offCover_sound_of_equal_charges Q R cover cls A
  · intro K ι hi q
    let b := cover.classify ι
    let K' := K.cast count
    have wall : (l.toLayout.mesh w).box K' = Q.mesh.box K := box_cast_eq _ _ same K
    have unresolved : ∃ ι ∉ Q.mesh.resolved K, cover.classify ι = b := ⟨ι,hi,rfl⟩
    have active : ∃ ι, ι ∈ cover.modes b := ⟨ι,rfl⟩
    have chargeCover : (A K b).charges.Covers (Q.charges (some K)) (cover.modes b) (offRegion Q K) := by
      have hc := ModeCoverCellCharges.covers l w (same.symm ▸ mesh) ccheck cover named K' b active
      change (ModeCoverCellCharges.entryCharges (l.charges w) K' (Q.mesh.box K)
        (ModeCoverCellCharges.bucketRow (l.charges w).keys cover b)).Covers
        ((l.charges w).modeCharges K' (Q.mesh.box K)) (cover.modes b) ((Q.mesh.box K).rect ∩ halfPlane)
      rwa [wall] at hc
    exact pointCondition_of_passes w Q cover b cls (A K b) (Q.charges (some K)) (offRegion Q K)
      links (pieces K b unresolved) Set.inter_subset_right
      ((Shape.cell_measurable (Q.mesh.box K)).inter Shape.halfPlane_measurable) chargeCover
      (L.coefficients cls (.cell K' b)) (L.cellCharges K' b) (L.cellShiftMap K' b) (L.guard (.cell K' b))
      (samples K b unresolved)
      (fun p _ => by
        have h := ModeCoverCellCharges.chargeMap_eval l K' (ModeCoverCellCharges.bucketRow l.chargeKey cover b) w p
        change (L.cellCharges K' b).eval (FarField.planeInput w p) =
          ChargedCoverReplay.chargeArgs (ModeCoverCellCharges.entryCharges (l.charges w) K' (Q.mesh.box K)
            (ModeCoverCellCharges.bucketRow l.chargeKey cover b)) p
        rw [←wall]
        exact h)
      (fun p _ => L.cellShiftMap_eval w K' b chart hL p) (pass K b unresolved) q
  · intro K ι hi
    let K' := K.cast count
    have read : R.entryCharges K ι = (l.charges w).entryCharges K' ((l.toLayout.mesh w).box K') ι :=
      entryCharges_toPaper (l.fields w D same) Q same K ι
    rw [read]
    change (l.charges w).entryCharges K' ((l.toLayout.mesh w).box K') ι =
      ModeCoverCellCharges.entryCharges (l.charges w) K' (Q.mesh.box K)
        (ModeCoverCellCharges.bucketRow (l.charges w).keys cover (cover.classify ι))
    rw [show (l.toLayout.mesh w).box K' = Q.mesh.box K by exact box_cast_eq _ _ same K]
    exact ModeCoverCellCharges.entryCharges_eq (l.charges w) K' (Q.mesh.box K) cover named
      (cover.classify ι) ι rfl

end
end AlpogeBuckmaster.Translation.ModeCoverNative
