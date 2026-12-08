import Translation.AssemblyCellBlocks

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks
open Breakdown.CertCell Breakdown.CertCell.Assembly
open Breakdown.CellCert.CellAnalysis
open Breakdown.CellCert.CellAnalysis.CellScalars (rHat)
open Classical
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

def bulkRadius (box : CellBox) (p : ℝ × ℝ) : ℝ :=
  if box.IsAxis then 1 else p.1

private theorem restore_axis_trace (box : CellBox) (p : ℝ × ℝ) (f q : ℂ) :
    let bulk := (bulkRadius box p : ℂ) * f - q
    (if box.IsAxis ∧ p.1 = 0 then bulk - f else bulk) = (rHat box p : ℂ) * f - q := by
  by_cases h : box.r₁ = 0
  · by_cases hp : p.1 = 0
    · simp [bulkRadius, CellBox.IsAxis, rHat, CellBox.lineWeight, h, hp]
    · simp [bulkRadius, CellBox.IsAxis, rHat, CellBox.lineWeight, h, hp]
  · simp [bulkRadius, CellBox.IsAxis, rHat, CellBox.lineWeight, h]

def rowTailProjection (A : AssemblyEntry D R) (K : Fin D.mesh.count)
    (i : Fin (A.blocks K).rowCount) (ι : Label) (j : Fin 12) (p : ℝ × ℝ) : ℂ :=
  let deg := ((R.layouts K).layout ι).degCoef
  let q := if j.val < 9 then deg else deg - 1
  (D.mesh.box K).proj q q
    (fun p' => (rHat (D.mesh.box K) p' : ℂ) * rowCrossTest D K (A.blocks K) i ι p' j) p

/-- A projection bridge may identify the bulk polynomial on the closed cell.
The pointwise value on the axis then follows from the decoded trace correction. -/
def BulkTailMatches (L : Axes D R) (w : Tables L)
    (actuatorModel : Fin D.mesh.count → ℕ → ℝ → Breakdown.Space → Breakdown.Space) : Prop :=
  let A := decodeAssembly L w actuatorModel
  ∀ K i ι, ι ∈ D.mesh.resolved K → ∀ p ∈ (D.mesh.box K).rect, ∀ j,
    (tailPoly L w K i ι j).eval (D.mesh.box K) p =
    (bulkRadius (D.mesh.box K) p : ℂ) * rowCrossTest D K (A.blocks K) i ι p j -
      rowTailProjection A K i ι j p

theorem row_tail_of_bulk {L : Axes D R} {w : Tables L}
    {actuatorModel : Fin D.mesh.count → ℕ → ℝ → Breakdown.Space → Breakdown.Space}
    (bulk : BulkTailMatches L w actuatorModel) :
    let A := decodeAssembly L w actuatorModel
    ∀ K i ι, ι ∈ D.mesh.resolved K → ∀ p ∈ (D.mesh.box K).rect, ∀ j : Fin 12,
      (A.blocks K).rowTailTest i ι p j =
        (rHat (D.mesh.box K) p : ℂ) * rowCrossTest D K (A.blocks K) i ι p j
          - (D.mesh.box K).proj (if j.val < 9 then ((R.layouts K).layout ι).degCoef
                else ((R.layouts K).layout ι).degCoef - 1)
              (if j.val < 9 then ((R.layouts K).layout ι).degCoef else ((R.layouts K).layout ι).degCoef - 1)
              (fun p' => (rHat (D.mesh.box K) p' : ℂ) * rowCrossTest D K (A.blocks K) i ι p' j) p := by
  intro A K i ι hi p hp j
  rw [rowTail_eq L w actuatorModel K i ι p j, bulk K i ι hi p hp j]
  exact restore_axis_trace _ _ _ _

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks
