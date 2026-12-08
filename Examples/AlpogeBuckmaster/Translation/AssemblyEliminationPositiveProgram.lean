import Translation.AssemblyEliminationFormCertificate
import Translation.AssemblyEliminationViews

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates ComplexNode TreeCandidate.Program Matrix
open Breakdown.CertCell CellCalculus CellCalculusRecord Assembly
open CellReduction (SharedRows)
open AssemblyElimination
open scoped ComplexOrder
open private hermitian_of_pass from Translation.AssemblyCellLayerResiduals
noncomputable section

private def positiveWeightArgs (a : Values P (CMat n n)) :
    TensorMap [P,CVec n] [CMat n n,CVec n] :=
  let parent : TensorMap [P,CVec n] [P] := .ret (.cons .here .nil)
  let query : TensorMap [P,CVec n] [CVec n] := .ret (.cons (.next .here) .nil)
  (parent.pipeMaps a).pairMaps query

private theorem positiveWeightArgs_at (a : Values P (CMat n n)) (w : Tensor P) (x : Tensor (CVec n)) :
    (positiveWeightArgs a).eval (.cons w (.cons x .nil)) =
      .cons (TreeCandidate.Program.read a w) (.cons x .nil) := by
  unfold positiveWeightArgs
  rw [TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change (a.eval (.cons w .nil)).append (.cons x .nil) = _
  rw [readTuple]
  rfl

def positiveWeightCertificate (a : Values P (CMat n n)) : Certificate P [CVec n] :=
  let x := positiveWeightArgs a
  let raw := positiveForm n
  ⟨⟨raw.premise.shapes,x.pipeMaps raw.premise.residuals⟩,
    ⟨raw.conclusion.shapes,x.pipeMaps raw.conclusion.residuals⟩⟩

theorem positiveWeightCertificate_sound (a : Values P (CMat n n)) (w : Tensor P)
    (pass : IncludedAt w (positiveWeightCertificate a).premise (positiveWeightCertificate a).conclusion) :
    Passes (positiveForm n) (TreeCandidate.Program.read a w) := by
  intro xs hx
  cases xs with
  | cons x tail =>
    cases tail
    have prior : (positiveWeightCertificate a).premise.Mem w (.cons x .nil) := by
      simpa only [positiveWeightCertificate, Region.Mem, TensorMap.pipeMaps_eval,
        positiveWeightArgs_at] using hx
    simpa only [positiveWeightCertificate, Region.Mem, TensorMap.pipeMaps_eval,
      positiveWeightArgs_at] using pass (.cons x .nil) prior

def CellPlan.guards (p : CellPlan n) (v : p.Inputs P vars k) (mesh : CellMesh.Layout n) (order : ℕ) :
    SharedRows P :=
  [⟨_,p.inverseCertificate v⟩,⟨_,p.bandCertificate v mesh order⟩] ++
    (List.finRange n).map fun K => ⟨_, positiveWeightCertificate (p.squareView v K 3)⟩

theorem CellPlan.guards_of_witness {shift : RowShift.Layout n} (l : FiniteLayout P shift k)
    (D : CellLayerData k C e m) (p : CellPlan n) (v : p.Inputs P l.rowCount k) (order : ℕ)
    (w : (p.guards v shift.mesh order).certificate.witness)
    (same : l.toLayout.mesh w.val = D.mesh) (order_eq : D.azimuthOrder = order) (K : Fin D.mesh.count) :
    let L := p.axes l w.val D same
    let W := v.blockTables l w.val D same
    let B := decodeBlocks L W (AssemblyRows.cellActuatorModel (l.withCharges w.val D same)) K
    TreeGauge.EntriesVanish (rowInverseResidual L W K) ∧ B.rowWeight.PosDef ∧
    (0 ≤ B.bandSlack ∧ B.bandSlack < 1) ∧
    (∀ ι ∈ D.mesh.band K,
      (labelAzimuth D.azimuthOrder ι ≠ 0 ∧ labelAzimuth D.azimuthOrder ι ^ 2 ≠ 1) ∧
      ∀ j : Fin 12, if 9 ≤ j.val then 0 ≤ B.bandWeight ι j else 0 < B.bandWeight ι j) := by
  intro L W B
  let inv := p.inverseCertificate v
  let band := p.bandCertificate v shift.mesh order
  let idx : Fin n := K.cast (congrArg CellMesh.count same).symm
  let A := p.squareView v idx 3
  let positive := positiveWeightCertificate A
  let x : inv.witness := ⟨w.val, (p.guards v shift.mesh order).pass w ⟨_,inv⟩ (by simp [CellPlan.guards, inv])⟩
  let y : band.witness := ⟨w.val, (p.guards v shift.mesh order).pass w ⟨_,band⟩ (by simp [CellPlan.guards, band])⟩
  have hp : ⟨_,positive⟩ ∈ p.guards v shift.mesh order := by
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩
  have h := p.inverse_of_witness l D v x same K
  have weight := positiveWeightCertificate_sound A w.val ((p.guards v shift.mesh order).pass w ⟨_,positive⟩ hp)
  have eval := p.squareView_at l w.val D same v K .weight
  change TreeCandidate.Program.read A w.val = (W K).rowWeight at eval
  rw [eval] at weight
  have herm := hermitian_of_pass B.rowWeight h.2
  have pd : B.rowWeight.PosDef := positiveForm_posDef ⟨(W K).rowWeight,weight⟩ herm
  exact ⟨h.1, pd, p.band_of_witness l D v order y same order_eq K⟩

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
