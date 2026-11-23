import Translation.AssemblyRowCrossCoefficients
import Auxiliary.TreeGaugeKernel

namespace AlpogeBuckmaster.Translation.AssemblyRows
open Breakdown.CertCell Assembly Breakdown.CellCert.CellAnalysis
open AssemblyElimination (BandFields Coeff eval ofCoeff)
open NumericalCertificates ComplexNode
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

/-- Bounds for the common degree include the actual test and model slices used
on both the band and resolved modes. -/
structure CrossDegreeBounds (A : AssemblyEntry D R) (degree : Fin D.mesh.count → ℕ) : Prop where
  test : ∀ K i a, (rowTestPoly D K (A.blocks K) i a).deg ≤ degree K
  velocity : ∀ K i ι, ι ∈ D.mesh.band K ∪ D.mesh.resolved K → ∀ a,
    (D.model.velocity.comp K ((A.blocks K).rowLabel i - ι) a).deg ≤ degree K
  vorticity : ∀ K i ι, ι ∈ D.mesh.band K ∪ D.mesh.resolved K → ∀ a,
    (D.model.vorticity.comp K ((A.blocks K).rowLabel i - ι) a).deg ≤ degree K

def rowCrossCoefficients {A : AssemblyEntry D R} {degree : Fin D.mesh.count → ℕ}
    (degrees : CrossDegreeBounds A degree) (K : Fin D.mesh.count) (i : Fin (A.blocks K).rowCount)
    (ι : ℤ × ℤ) (hι : ι ∈ D.mesh.band K ∪ D.mesh.resolved K) (j : Fin 12) :
    Coeff (degree K + degree K) :=
  crossCoefficients
    (fun a => crossPad _ (degrees.velocity K i ι hι a))
    (fun a => crossPad _ (degrees.vorticity K i ι hι a))
    (fun a => crossPad _ (degrees.test K i a)) j

theorem rowCrossCoefficients_eval {A : AssemblyEntry D R} {degree : Fin D.mesh.count → ℕ}
    (degrees : CrossDegreeBounds A degree) (mesh : IsCellMesh D.mesh) (K : Fin D.mesh.count)
    (i : Fin (A.blocks K).rowCount) (ι : ℤ × ℤ) (hι : ι ∈ D.mesh.band K ∪ D.mesh.resolved K)
    (p : ℝ × ℝ) (hp : p ∈ (D.mesh.box K).rect) (j : Fin 12) :
    eval (D.mesh.box K) (rowCrossCoefficients degrees K i ι hι j) p =
      rowCrossTest D K (A.blocks K) i ι p j := by
  have hz : 0 ≤ p.2 := (mesh.box_valid K).z_order.1.trans hp.2.1
  unfold rowCrossCoefficients rowCrossTest
  rw [crossCoefficients_eval]
  simp_rw [crossPad_eval]
  have hv : modelVelocity D K ((A.blocks K).rowLabel i - ι) p =
      fun a => (D.model.velocity.comp K ((A.blocks K).rowLabel i - ι) a).eval (D.mesh.box K) p := by
    funext a
    simp [modelVelocity, CellVecField.planeValue, labelValueAt, hz]
  have ho : modelVorticity D K ((A.blocks K).rowLabel i - ι) p =
      fun a => (D.model.vorticity.comp K ((A.blocks K).rowLabel i - ι) a).eval (D.mesh.box K) p := by
    funext a
    simp [modelVorticity, CellVecField.planeValue, labelValueAt, hz]
  rw [hv, ho]

/-- Coefficient equality tests use the actual band-field row table. A common
zero-extended degree also covers a band table stored at a smaller degree. -/
def BandCrossChecks {A : AssemblyEntry D R} {degree bandDegree : Fin D.mesh.count → ℕ}
    (degrees : CrossDegreeBounds A degree)
    (F : ∀ K, BandFields (CellVars D R K) (A.blocks K).rowCount (bandDegree K)) : Prop :=
  ∀ K i (ι : D.mesh.band K) (j : Fin 12),
    let d := max (bandDegree K) (degree K + degree K)
    TreeGauge.EntriesVanish (fun o : Coord [d+1, d+1] =>
      crossPad (ofCoeff ((F K).row i ι.1 j)) (le_max_left ..) (o 0) (o 1) -
      crossPad (ofCoeff (rowCrossCoefficients degrees K i ι.1
        (Finset.mem_union_left _ ι.2) j)) (le_max_right ..) (o 0) (o 1))

theorem rowBand_of_crossChecks {A : AssemblyEntry D R} {degree bandDegree : Fin D.mesh.count → ℕ}
    {degrees : CrossDegreeBounds A degree}
    {F : ∀ K, BandFields (CellVars D R K) (A.blocks K).rowCount (bandDegree K)}
    (linked : ∀ K, (F K).Matches (B := A.blocks K) (D.mesh.box K) (D.mesh.band K))
    (mesh : IsCellMesh D.mesh) (checks : BandCrossChecks degrees F)
    (K : Fin D.mesh.count) (i : Fin (A.blocks K).rowCount) (ι : ℤ × ℤ) (hι : ι ∈ D.mesh.band K)
    (p : ℝ × ℝ) (hp : p ∈ (D.mesh.box K).rect) :
    (A.blocks K).rowBand i ι p = rowCrossTest D K (A.blocks K) i ι p := by
  funext j
  let d := max (bandDegree K) (degree K + degree K)
  let left := crossPad (ofCoeff ((F K).row i ι j)) (show bandDegree K ≤ d from le_max_left ..)
  let right := crossPad (ofCoeff (rowCrossCoefficients degrees K i ι (Finset.mem_union_left _ hι) j))
    (show degree K + degree K ≤ d from le_max_right ..)
  have eq : left = right := by
    funext u v
    exact sub_eq_zero.mp ((checks K i ⟨ι, hι⟩ j).at u v)
  calc
    _ = eval (D.mesh.box K) left p := by
      rw [(linked K).row ι hι i j p]
      exact (crossPad_eval (D.mesh.box K) p (ofCoeff ((F K).row i ι j))
        (show bandDegree K ≤ d from le_max_left ..)).symm
    _ = eval (D.mesh.box K) right p := congrArg (fun c => eval (D.mesh.box K) c p) eq
    _ = _ := by
      have hpad := crossPad_eval (D.mesh.box K) p
        (ofCoeff (rowCrossCoefficients degrees K i ι (Finset.mem_union_left _ hι) j))
        (show degree K + degree K ≤ d from le_max_right ..)
      exact hpad.trans (rowCrossCoefficients_eval degrees mesh K i ι (Finset.mem_union_left _ hι) p hp j)

end
end AlpogeBuckmaster.Translation.AssemblyRows
