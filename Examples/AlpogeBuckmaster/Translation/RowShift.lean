import Auxiliary.RowShift
import Translation.RowDivergence
import Auxiliary.ShiftScalars

namespace AlpogeBuckmaster.Translation.RowShift
open NumericalCertificates Breakdown.CertCell Breakdown.CellCert.CellAnalysis
noncomputable section

/-- The decoded mesh and test polynomials satisfy the authors' row predicate
with the cap read from the scalar table used by the shift estimates. -/
theorem isRowValues_of_witness (s : Layout n) (w : (certificate s).witness) :
    Instance.IsRowValues
      (CellMesh.decodeMesh s.rows.mesh (RowFamily.meshData s.rows (rowData s w.val)))
      (RowFamily.decodeRows s.rows (rowData s w.val)) s.rows.azimuthOrder
      (ShiftEnclosure.packedEntry (shiftData s w.val) 0 ScalarField.rowWeightMax.column) := by
  rw [← shared_weight_cap]
  exact RowFamily.isRowValues_of_witness s.rows (rowWitness s w)

/-- The shared cap obeys the prescribed normalization in the Appendix B scalar
checks. No separate value or identity for the cap is an input. -/
theorem weight_cap_fixed (s : Layout n) (w : (certificate s).witness) :
    RowFamily.weightCap s.rows (rowData s w.val) = 400 * (1 + 1/(2:ℝ)^18) := by
  rw [shared_weight_cap]
  have h := ShiftEnclosure.scalar_fixed s.shift (shiftWitness s w) .rowWeightMax
    (400*(2^18+1)) (2^18) (by decide)
  norm_num at h ⊢
  exact h

end
end AlpogeBuckmaster.Translation.RowShift
