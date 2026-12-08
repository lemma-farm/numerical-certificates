import Translation.AssemblyCellLayerProjectedTail
import Translation.AssemblyRowProjection
import Translation.AssemblyRowPhysicalCoefficients

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks
open NumericalCertificates RealNode
open Breakdown.CertCell Breakdown.CertCell.Assembly Breakdown.CellCert.CellAnalysis
open AssemblyRows AssemblyElimination
noncomputable section

private def comparisonDegree (tail source low : CellPoly) :=
  max tail.deg (max source.deg low.deg)

private def PolynomialDifferenceCheck (tail source low : CellPoly) : Prop :=
  let q := comparisonDegree tail source low
  let x := crossPad tail (show tail.deg ≤ q from le_max_left ..)
  let y := crossPad source (show source.deg ≤ q from (le_max_left _ _).trans (le_max_right _ _))
  let z := crossPad low (show low.deg ≤ q from (le_max_right _ _).trans (le_max_right _ _))
  TreeGauge.EntriesVanish (fun o : Coord [q+1,q+1] => x (o 0) (o 1) - (y (o 0) (o 1) - z (o 0) (o 1)))

private theorem polynomialDifference_of_check (tail source low : CellPoly)
    (h : PolynomialDifferenceCheck tail source low) (box : CellBox) (p : ℝ × ℝ) :
    tail.eval box p = source.eval box p - low.eval box p := by
  let q := comparisonDegree tail source low
  have ht : tail.deg ≤ q := le_max_left ..
  have hs : source.deg ≤ q := (le_max_left _ _).trans (le_max_right _ _)
  have hl : low.deg ≤ q := (le_max_right _ _).trans (le_max_right _ _)
  have eq : crossPad tail ht = crossPad source hs - crossPad low hl := by
    funext i j
    exact sub_eq_zero.mp (TreeGauge.EntriesVanish.at h i j)
  rw [← crossPad_eval box p tail ht, ← crossPad_eval box p source hs, ← crossPad_eval box p low hl, eq]
  simp [eval, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

def projectedDegree (R : CellCalculus.CellCalculusEntry D) (K : Fin D.mesh.count)
    (ι : Label) (strain : Bool) : ℕ :=
  let d := ((R.layouts K).layout ι).degCoef
  if strain then d else d - 1

private abbrev isStrain (j : Fin 12) : Bool := decide (j.val < 9)

structure TailProjectionTables (A : AssemblyEntry D R) where
  low : ∀ K, Fin (A.blocks K).rowCount → (ι : D.mesh.resolved K) → (j : Fin 12) →
    ProjectionPower (projectedDegree R K ι.1 (isStrain j)) → ℂ
  inverse : ∀ K (ι : D.mesh.resolved K) (strain : Bool),
    Matrix (ProjectionPower (projectedDegree R K ι.1 strain))
      (ProjectionPower (projectedDegree R K ι.1 strain)) ℂ

variable {L : Axes D R} {w : Tables L}
variable {actuatorModel : Fin D.mesh.count → ℕ → ℝ → Breakdown.Space → Breakdown.Space}

structure TailProjectionChecks
    (degrees : CrossDegreeBounds (decodeAssembly L w actuatorModel) degree)
    (T : TailProjectionTables (decodeAssembly L w actuatorModel)) : Prop where
  normal : ∀ K i (ι : D.mesh.resolved K) j,
    ProjectionChecks (D.mesh.box K) (tailSourcePoly degrees K i ι j)
      (projectedDegree R K ι.1 (isStrain j)) (T.low K i ι j) (T.inverse K ι (isStrain j))
  bulk : ∀ K i (ι : D.mesh.resolved K) j,
    PolynomialDifferenceCheck (tailPoly L w K i ι.1 j) (tailSourcePoly degrees K i ι j)
      (physicalCoefficients (D.mesh.box K) (T.low K i ι j))

theorem bulkTailMatches_of_projectionChecks
    {degrees : CrossDegreeBounds (decodeAssembly L w actuatorModel) degree}
    {T : TailProjectionTables (decodeAssembly L w actuatorModel)}
    (mesh : IsCellMesh D.mesh) (h : TailProjectionChecks degrees T) :
    BulkTailMatches L w actuatorModel := by
  intro K i ι hi p hp j
  let A := decodeAssembly L w actuatorModel
  let ι' : D.mesh.resolved K := ⟨ι, hi⟩
  let box := D.mesh.box K
  have hproj := proj_eq_of_checks box (mesh.box_valid K)
    (tailSourcePoly_ae degrees mesh K i ι' j).symm (h.normal K i ι' j)
  have low : rowTailProjection A K i ι j p =
      (physicalCoefficients box (T.low K i ι' j)).eval box p := by
    rw [physicalCoefficients_eval box (mesh.box_valid K)]
    have hq : projectedDegree R K ι (isStrain j) =
        (if j.val < 9 then ((R.layouts K).layout ι).degCoef else ((R.layouts K).layout ι).degCoef - 1) := by
      simp [projectedDegree]
    unfold rowTailProjection
    simp only [← hq]
    rw [hproj]
    rfl
  rw [polynomialDifference_of_check _ _ _ (h.bulk K i ι' j), tailSourcePoly_eval degrees mesh K i ι' j p hp, low]

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks
