import Translation.AssemblyRowFunctionalNativeBandReplay
import Translation.AssemblyEntryChecksNative

namespace AlpogeBuckmaster.Translation.AssemblyRows.NativeBand

open NumericalCertificates
open TreeCandidate.Program (read)
open AssemblyEntryChecksNative (vanish Queries)
open AssemblyElimination (BandFields)
open Breakdown.CertCell Breakdown.CertCell.Assembly

noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

/-- Each view carries the concrete row and harmonic addresses used by the band comparison. -/
structure SlotViews (A : AssemblyEntry D R) (P : TensorTy)
    (degree bandDegree : Fin D.mesh.count → ℕ) where
  stored : ∀ K, Fin (A.blocks K).rowCount → D.mesh.band K → Fin 12 → Coefficients P (bandDegree K)
  velocity : ∀ K, Fin (A.blocks K).rowCount → D.mesh.band K → Fin 3 → Coefficients P (degree K)
  vorticity : ∀ K, Fin (A.blocks K).rowCount → D.mesh.band K → Fin 3 → Coefficients P (degree K)
  test : ∀ K, Fin (A.blocks K).rowCount → Fin 3 → Coefficients P (degree K)

def SlotViews.residual {A : AssemblyEntry D R} {degree bandDegree : Fin D.mesh.count → ℕ}
    (v : SlotViews A P degree bandDegree) (K : Fin D.mesh.count) (i : Fin (A.blocks K).rowCount)
    (ι : D.mesh.band K) (j : Fin 12) : Coefficients P (max (bandDegree K) (degree K+degree K)) :=
  bandResidual j (v.stored K i ι j) (v.velocity K i ι) (v.vorticity K i ι) (v.test K i)

structure SlotViews.Linked {A : AssemblyEntry D R} {degree bandDegree : Fin D.mesh.count → ℕ}
    (v : SlotViews A P degree bandDegree) (w : Tensor P)
    (bounds : CrossDegreeBounds A degree)
    (fields : ∀ K, BandFields (CellVars D R K) (A.blocks K).rowCount (bandDegree K)) : Prop where
  stored : ∀ K i (ι : D.mesh.band K) j, tableCoeff (read (v.stored K i ι j) w) = (fields K).row i ι.1 j
  velocity : ∀ K i (ι : D.mesh.band K) a, tableCoeff (read (v.velocity K i ι a) w) =
    crossPad (D.model.velocity.comp K ((A.blocks K).rowLabel i - ι.1) a)
      (bounds.velocity K i ι.1 (Finset.mem_union_left _ ι.2) a)
  vorticity : ∀ K i (ι : D.mesh.band K) a, tableCoeff (read (v.vorticity K i ι a) w) =
    crossPad (D.model.vorticity.comp K ((A.blocks K).rowLabel i - ι.1) a)
      (bounds.vorticity K i ι.1 (Finset.mem_union_left _ ι.2) a)
  test : ∀ K i a, tableCoeff (read (v.test K i a) w) =
    crossPad (rowTestPoly D K (A.blocks K) i a) (bounds.test K i a)

/-- The compiled residual is the finite coefficient difference on the paper fields. -/
theorem SlotViews.residual_read {A : AssemblyEntry D R} {degree bandDegree : Fin D.mesh.count → ℕ}
    {v : SlotViews A P degree bandDegree} {w : Tensor P}
    {bounds : CrossDegreeBounds A degree}
    {fields : ∀ K, BandFields (CellVars D R K) (A.blocks K).rowCount (bandDegree K)}
    (linked : v.Linked w bounds fields) (K : Fin D.mesh.count) (i : Fin (A.blocks K).rowCount)
    (ι : D.mesh.band K) (j : Fin 12) :
    read (v.residual K i ι j) w =
      fun o => crossPad (AssemblyElimination.ofCoeff ((fields K).row i ι.val j))
          (le_max_left ..) (o 0) (o 1) -
        crossPad (AssemblyElimination.ofCoeff (rowCrossCoefficients bounds K i ι.val
          (Finset.mem_union_left _ ι.2) j)) (le_max_right ..) (o 0) (o 1) := by
  rw [SlotViews.residual, bandResidual_read, linked.stored]
  simp only [linked.velocity, linked.vorticity, linked.test, rowCrossCoefficients] <;> rfl

theorem bandCrossChecks_of_slots {A : AssemblyEntry D R} {degree bandDegree : Fin D.mesh.count → ℕ}
    {v : SlotViews A P degree bandDegree} {w : Tensor P}
    {bounds : CrossDegreeBounds A degree}
    {fields : ∀ K, BandFields (CellVars D R K) (A.blocks K).rowCount (bandDegree K)}
    (linked : v.Linked w bounds fields)
    (checked : ∀ K i (ι : D.mesh.band K) j, TreeGauge.EntriesVanish (read (v.residual K i ι j) w)) :
    BandCrossChecks bounds fields := by
  intro K i ι j
  have h := checked K i ι j
  rw [SlotViews.residual_read linked] at h
  exact h

/-- Compile all residuals in a fixed finite row and harmonic grid. -/
def bandRegionsFor (rows : Fin n → ℕ) (band : Fin n → Finset (ℤ × ℤ))
    (degree : Fin n → ℕ)
    (residual : ∀ K, Fin (rows K) → band K → Fin 12 → Coefficients P (degree K)) :
    List (Region P Queries) :=
  (List.finRange n).flatMap fun K =>
    (List.finRange (rows K)).flatMap fun i =>
      (band K).attach.toList.flatMap fun ι =>
        (List.finRange 12).map fun j => vanish (residual K i ι j)

end
end AlpogeBuckmaster.Translation.AssemblyRows.NativeBand
