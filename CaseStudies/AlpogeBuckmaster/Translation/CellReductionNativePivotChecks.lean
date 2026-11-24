import Translation.CellReductionNativePivot
import Translation.CellReductionNativePivotBasis

namespace AlpogeBuckmaster.Translation.CellCalculusRecord
open NumericalCertificates RealNode ComplexNode
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open private axis_eq from Translation.CellCalculusLayout
noncomputable section

variable {P : TensorTy} {s : RowShift.Layout n} {k : ℕ}

set_option maxHeartbeats 700000 in
/-- A passing native basis certificate supplies the exact block link, using
the row certificate's own mesh and axis decision. -/
theorem Layout.nativeParameterSlices_linked_of_pass (l : Layout P s k) (b : NativePivotBases P s)
    (inverse : ∀ K (ι : (s.mesh.cells K).resolved),
      TensorMap [P] [CMat (l.params.rows K ι) (l.params.rows K ι)])
    (w : Tensor P) (row : (RowShift.certificate s).witness) (same : row.val = l.rowData w)
    (pass : IncludedAt w (l.pivotBasisCertificate b).premise (l.pivotBasisCertificate b).conclusion) :
    ∀ K ι, (((l.nativeParameterSlices b inverse).values K ι).eval (.cons w .nil)).get .here =
      (((l.plan w).selection K ι).blockTensor) := by
  intro K ι
  have axis : ((l.mesh w).box K).r₁ = 0 ↔ (s.mesh.cells K).axis = true := by
    change ((CellCalculusLayout.mesh s (l.rowData w)).box K).r₁ = 0 ↔ _
    rw [← same]
    exact axis_eq s row K
  have box : IsCellBox ((l.mesh w).box K) := by
    change IsCellBox ((CellCalculusLayout.mesh s (l.rowData w)).box K)
    rw [← same]
    have valid : IsCellMesh (CellCalculusLayout.mesh s row.val) :=
      RowFamily.mesh_valid s.rows (RowShift.rowWitness s row)
    exact valid.box_valid K
  exact l.nativeParameterSlices_linked b inverse w K ι axis box
    (l.nativeBasis_checked_of_pass b w pass K ι axis)

end
end AlpogeBuckmaster.Translation.CellCalculusRecord
