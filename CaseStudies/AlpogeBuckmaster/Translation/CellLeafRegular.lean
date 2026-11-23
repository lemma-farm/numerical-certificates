import Translation.CellLeafData
import Translation.CellLeafMatrix

namespace AlpogeBuckmaster.Translation.CellLeaf
open NumericalCertificates MeasureTheory Breakdown.CertCell Breakdown.CertCell.CellCalculus
open Breakdown.CellCert.CellAnalysis
noncomputable section

/-- The matrix is a physical polynomial on every resolved label. All other
labels evaluate to the zero matrix, including in the all-label entry check. -/
theorem regular (s : Layout P n) (w : Tensor P) (K : Fin n) (i : CellMesh.Key) (box : CellBox) :
    (∀ a b, Measurable (fun p => (decode s w K).localMatrix i p a b)) ∧
    ∃ C : ℝ, ∀ p ∈ box.rect, ∀ a b, ‖(decode s w K).localMatrix i p a b‖ ≤ C := by
  by_cases hi : i ∈ (s.mesh.cells K).resolved
  · simpa only [decode, localMatrix, dite_eq_left hi, matrixAt] using
      matrixAt_regular (projected (s.field K ⟨i,hi⟩).coefficients w) box
  · simp only [decode, localMatrix, dite_eq_right hi, Matrix.zero_apply, norm_zero]
    exact ⟨fun _ _ => measurable_const, 0, fun _ _ _ _ => le_rfl⟩

theorem entry_leaves (s : Layout P n) (w : Tensor P) {D : CellLayerData k C nE nM}
    (count : D.mesh.count = n) (R : CellCalculusEntry D) :
    ∀ K i a b, AEStronglyMeasurable (fun p => ((withLeaves s w count R).leaves K).localMatrix i p a b)
      (volume.restrict (D.mesh.box K).rect) ∧
      ∃ c : ℝ, ∀ p ∈ (D.mesh.box K).rect, ‖((withLeaves s w count R).leaves K).localMatrix i p a b‖ ≤ c := by
  intro K i a b
  obtain ⟨meas,C,bounded⟩ := regular s w (Fin.cast count K) i (D.mesh.box K)
  exact ⟨(meas a b).aestronglyMeasurable,C,fun p hp => bounded p hp a b⟩

end
end AlpogeBuckmaster.Translation.CellLeaf
