import Auxiliary.PotentialLayout
import Translation.CellMesh
import Translation.CellPolynomials

namespace AlpogeBuckmaster.Translation.PotentialEntry

open NumericalCertificates Breakdown.CertCell
noncomputable section

/-- Decode every coefficient used by the cell field, including coefficients
for the reflected label. Unstored labels have the zero polynomial. -/
def decodePinCells (s : PinCellLayout P n) (w : Tensor P) : CellMatField n where
  labels := s.labels
  comp i l a b :=
    if h : l ∈ s.coefficientLabels i then
      let p := s.polynomial i ⟨l, h⟩ a b
      CellPolynomials.decodeCellPoly p.degree (read p.data w)
    else CellPoly.zero

theorem pinCells_poly (s : PinCellLayout P n) (w : Tensor P) (i : Fin n) (l : CellMesh.Key)
    (h : l ∈ s.coefficientLabels i) (a b : Fin 3) :
    (decodePinCells s w).comp i l a b =
      CellPolynomials.decodeCellPoly (s.polynomial i ⟨l,h⟩ a b).degree (read (s.polynomial i ⟨l,h⟩ a b).data w) := by
  simp [decodePinCells, h]

/-- Transport cell coefficients across equality of complete meshes. The
pointwise field uses the corresponding physical boxes after transport. -/
theorem pinField_on_mesh {m n : Breakdown.CertCell.CellMesh}
    (h : m = n) (F : Fin k → CellMatField m.count) (azimuth : ℕ) :
    (fun i => (cast (congrArg CellMatField (congrArg Breakdown.CertCell.CellMesh.count h)) (F i)).field n.box azimuth) =
      fun i => (F i).field m.box azimuth := by
  subst n
  rfl

end
end AlpogeBuckmaster.Translation.PotentialEntry
