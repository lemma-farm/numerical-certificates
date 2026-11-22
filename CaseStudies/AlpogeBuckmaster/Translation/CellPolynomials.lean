import Auxiliary.CellMoments
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.CellPolynomials
open NumericalCertificates MeasureTheory Breakdown.CellCert.CellAnalysis

private def degreePair (d : ℕ) : Coord [d+1,d+1] ≃ Fin (d+1) × Fin (d+1) :=
  piFinTwoEquiv (fun i : Fin 2 => Fin ([d+1,d+1].get i))

/-- Interpret a finite complex coefficient table as the corresponding paper polynomial. -/
def decodeCellPoly (d : ℕ) (w : Tensor ⟨.complex,[d+1,d+1]⟩) : Breakdown.CertCell.CellPoly where
  deg := d
  coef i j := w ((degreePair d).symm (i,j))

private def scalar (x : ℝ) : Tensor R0 := fun _ => x

/-- Physical point evaluation of the decoded polynomial, including the
coordinate change on each axis and the complex coefficients. -/
theorem evaluate_cellPoly (d : ℕ) (w : Tensor ⟨.complex,[d+1,d+1]⟩)
    (K : CellBox) (p : ℝ × ℝ) (o : Coord []) :
    ((evaluate d).eval (.cons w (.cons (scalar K.r₁) (.cons (scalar K.r₂)
      (.cons (scalar K.z₁) (.cons (scalar K.z₂) (.cons (scalar p.1)
        (.cons (scalar p.2) .nil)))))))).get .here o = (decodeCellPoly d w).eval K p := by
  let ref (x a b : ℝ) : ℝ := ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (2*x-a-b)/(b-a)
  have hr (x a b) : ref x a b = referenceCoordinate a b x := by simp [ref, referenceCoordinate, Coord]
  let term (u : Coord [d+1,d+1]) : ℂ := w u * ((K.refR p.1 : ℂ)^(u 0).val) * ((K.refZ p.2 : ℂ)^(u 1).val)
  change (∑ u : Coord [d+1,d+1], ∑ _ : Coord [], ∑ _ : Coord [],
    w u * ((ref p.1 K.r₁ K.r₂ ^ ((u 0).val : ℤ).toNat : ℝ) : ℂ) *
      ((ref p.2 K.z₁ K.z₂ ^ ((u 1).val : ℤ).toNat : ℝ) : ℂ)) = _
  trans ∑ u, term u
  · simp [term, hr, referenceCoordinate, CellBox.refR, CellBox.refZ, Coord]
  rw [← (degreePair d).symm.sum_comp term, Fintype.sum_prod_type]
  rfl

/-- The moment multiplying a pair of complex test coefficients in
RowValues.testBlockMatrix, on the very rectangle and reference coordinates
used by the authors. The two factors are computed from its four endpoints. -/
theorem cellBox_moment (K : CellBox) (hK : IsCellBox K) {dr dz : ℕ}
    (i j : Fin (dr+1)) (k l : Fin (dz+1)) :
    (radialMoments dr .here (.next .here)).eval (endpoints K.r₁ K.r₂) (pairCoord i j) *
      (verticalMoments dz .here (.next .here)).eval (endpoints K.z₁ K.z₂) (pairCoord k l) =
    ∫ x in K.rect, (x.1 * (K.refR x.1) ^ (i.val+j.val)) * (K.refZ x.2) ^ (k.val+l.val) :=
  rectangle_moment hK.r_order.2 hK.z_order.2 i j k l

end AlpogeBuckmaster.Translation.CellPolynomials
