import Translation.AssemblyRowFunctionals
import Translation.AssemblyRowOwnQuadrature
import Translation.AssemblyRowCouplingQuadrature
import Translation.AssemblyRowActuatorQuadrature
import Translation.AssemblyEliminationHead

namespace AlpogeBuckmaster.Translation.AssemblyRows
open NumericalCertificates RealNode
open Breakdown.CertCell Breakdown.CertCell.Assembly Breakdown.CertCell.CellCalculus
open Breakdown.CellCert.CellAnalysis
open EnergyLeaf AssemblyElimination Matrix
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R}
variable {A : AssemblyEntry D R} {degree count : Fin D.mesh.count → ℕ}

private def finiteDatumRow (degrees : CrossDegreeBounds A degree)
    (basis : ∀ K, BasisTables (count K)) (K : Fin D.mesh.count)
    (i : Fin (A.blocks K).rowCount) (b : CellVar D.mesh K (R.layouts K))
    (azimuthOrder : ℕ) (inversePeriod : ℝ) : ℂ :=
  let B := A.blocks K
  let label := b.1
  let L := (R.layouts K).layout label.val
  (if label.val = B.rowLabel i then
    finiteOwnRowVector L (basis K) (labelAzimuth azimuthOrder label.val)
      (2 * Real.pi * (labelTime label.val : ℝ) * inversePeriod)
      (rowTestPoly D K B i) b.2
  else 0) + finiteCouplingRowVector degrees K i label (basis K) b.2

/-- The finite row input computes own, coupling, and actuator entries directly
from the shared basis, test, field, and face coefficients. -/
def finiteRowFunctionalMatrix (degrees : CrossDegreeBounds A degree)
    (basis : ∀ K, BasisTables (count K)) (K : Fin D.mesh.count) :
    Matrix (Fin (A.blocks K).rowCount) (CellVars D R K) ℂ :=
  fun i v => match v with
  | .inl (.inl datum) => finiteDatumRow degrees basis K i datum D.azimuthOrder D.model.periodInverse
  | .inr (.inl actuator) =>
    let B := A.blocks K
    finiteActuatorRow D K (B.rowLabel i) (rowTestPoly D K B i) actuator
  | _ => 0

theorem finiteRowFunctionalMatrix_eq (degrees : CrossDegreeBounds A degree)
    (basis : ∀ K, BasisTables (count K))
    (mesh : IsCellMesh D.mesh) (cell : CellCalculusConditions D R)
    (basisMatches : ∀ K, (basis K).Matches (R.layouts K).bases)
    (basisDegree : ∀ K (ι : D.mesh.resolved K), ((R.layouts K).layout ι.1).degCoef < count K)
    (actuator : ActuatorQuadratureMatches A) (K : Fin D.mesh.count) :
    finiteRowFunctionalMatrix degrees basis K = rowFunctionalMatrix A K := by
  ext i v
  rcases v with ((⟨ι, d⟩ | l) | (l | z))
  · obtain ⟨_, _, _, _, valid⟩ := (cell.layouts_valid K).layout_valid ι.1 ι.2
    have hb : (basis K).Matches ((R.layouts K).layout ι.1).bases := by
      rw [valid.bases_eq]
      exact basisMatches K
    have own := finiteOwnRowVector_eq ((R.layouts K).layout ι.1) (basis K)
      (labelAzimuth D.azimuthOrder ι.1 : ℝ) (2 * Real.pi * (labelTime ι.1 : ℝ) * D.model.periodInverse)
      (rowTestPoly D K (A.blocks K) i) hb (basisDegree K ι)
    have coupling := finiteCouplingRowVector_eq degrees mesh K i ι (basis K)
      valid.box_eq hb (basisDegree K ι)
    simp only [finiteRowFunctionalMatrix, finiteDatumRow, rowFunctionalMatrix, own, coupling]
  · rfl
  · exact (actuatorRow_entry_eq actuator mesh K i l).symm
  · rfl

/-- Compare the raw row map with the contracted numerical coefficients on
the same real row-range columns used by elimination. -/
def FiniteRowMapChecks (degrees : CrossDegreeBounds A degree)
    (basis : ∀ K, BasisTables (count K)) (W : RowEntry D R T)
    (width : Fin D.mesh.count → ℕ) (columns : ∀ K, RangeColumn T K ≃ Fin (width K)) : Prop :=
  ∀ K, TreeGauge.EntriesVanish
    (fun o : Coord [(A.blocks K).rowCount, width K] =>
      letI := T.slavedFintype
      (((A.blocks K).rowMap - finiteRowFunctionalMatrix degrees basis K) *
        rowRangeMatrixWithHead W K (finiteHeadUnit K)) (o 0) ((columns K).symm (o 1)))

theorem rowMapChecks_of_finite {degrees : CrossDegreeBounds A degree}
    {basis : ∀ K, BasisTables (count K)} {W : RowEntry D R T}
    {width : Fin D.mesh.count → ℕ} {columns : ∀ K, RangeColumn T K ≃ Fin (width K)}
    (mesh : IsCellMesh D.mesh) (cell : CellCalculusConditions D R)
    (basisMatches : ∀ K, (basis K).Matches (R.layouts K).bases)
    (basisDegree : ∀ K (ι : D.mesh.resolved K), ((R.layouts K).layout ι.1).degCoef < count K)
    (actuator : ActuatorQuadratureMatches A)
    (check : FiniteRowMapChecks degrees basis W width columns) :
    RowMapChecks A W width columns := by
  intro K
  have head : finiteHeadUnit (R := R) K = headUnit D R K :=
    funext fun ι => finiteHeadUnit_eq K ι (cell.layouts_valid K)
  simpa only [finiteRowFunctionalMatrix_eq degrees basis mesh cell basisMatches basisDegree actuator K,
    head, rowRangeMatrix] using check K

end
end AlpogeBuckmaster.Translation.AssemblyRows
