import Translation.RowGram
import Translation.RowDerivatives
import Translation.RowValues
import Mathlib.Algebra.MvPolynomial.Eval

namespace AlpogeBuckmaster.Translation.RowFamily
open NumericalCertificates Breakdown.CertCell Breakdown.CellCert.CellAnalysis CellPolynomials
open scoped ComplexOrder
noncomputable section

private abbrev Poly := MvPolynomial (Fin 2) ℂ
private abbrev C (z : ℂ) : Poly := MvPolynomial.C z

private def coordPoly (a b : ℝ) (i : Fin 2) : Poly :=
  (2*MvPolynomial.X i-C a-C b)*C ((b-a)⁻¹ : ℝ)

private def powerPoly (slope : Bool) (width : ℝ) (x : Poly) (n : ℕ) : Poly :=
  if slope then C n * x^(n-1) * C (2/width : ℝ) else x^n

private def fieldPoly (P : CellPoly) (K : CellBox) (dr dz : Bool) : Poly :=
  ∑ i, ∑ j, C (P.coef i j) * powerPoly dr (K.r₂-K.r₁) (coordPoly K.r₁ K.r₂ 0) i *
    powerPoly dz (K.z₂-K.z₁) (coordPoly K.z₁ K.z₂ 1) j

/-- Finite bivariate polynomial whose coefficients must vanish for a solenoidal row.
The two formal variables are physical radius and height. -/
def divergencePolynomial (K : CellBox) (m : ℤ) (P : Fin 3 → CellPoly) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 0 * fieldPoly (P 0) K true false + fieldPoly (P 0) K false false +
    C (Complex.I * (m : ℂ)) * fieldPoly (P 1) K false false +
    MvPolynomial.X 0 * fieldPoly (P 2) K false true

private def atPoint (p : ℝ × ℝ) : Poly →+* ℂ :=
  MvPolynomial.eval ![(p.1 : ℂ),(p.2 : ℂ)]

private theorem divergence_at (K : CellBox) (m : ℤ) (P : Fin 3 → CellPoly) (p : ℝ × ℝ) :
    atPoint p (divergencePolynomial K m P) =
      (p.1 : ℂ) * CellRows.radialDerivative (P 0) K p + (P 0).eval K p +
        (Complex.I*(m : ℂ)) * (P 1).eval K p + (p.1 : ℂ) * CellRows.verticalDerivative (P 2) K p := by
  simp [divergencePolynomial,fieldPoly,powerPoly,CellRows.radialDerivative,
    CellRows.verticalDerivative,CellPoly.eval,CellRows.powerSlope,CellBox.refR,CellBox.refZ,
    div_eq_mul_inv,mul_assoc,C,atPoint,coordPoly]

/-- The coefficient of each vertical monomial in the trace at reference radius -1. -/
def axisCoefficient (P : CellPoly) (j : Fin (P.deg+1)) : ℂ :=
  ∑ i, P.coef i j * (-1 : ℂ)^i.val

private theorem eval_on_axis (P : CellPoly) (K : CellBox) (valid : IsCellBox K) (axis : K.IsAxis)
    (p : ℝ × ℝ) (hp : p.1 = 0) (h : ∀ j, axisCoefficient P j = 0) : P.eval K p = 0 := by
  have lo : K.r₁ = 0 := axis
  have hi : K.r₂ ≠ 0 := (lo ▸ valid.r_order.2).ne'
  have ref : K.refR p.1 = -1 := by simp [CellBox.refR,hp,lo,hi]
  unfold CellPoly.eval
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.sum_mul,ref]
  simp only [Complex.ofReal_neg, Complex.ofReal_one]
  rw [show (∑ i, P.coef i j * (-1 : ℂ)^i.val) = 0 from h j, zero_mul]

/-- Sufficient checks on the finite row data. Polynomial equality tests all
coefficients, including the top radial degree created by multiplication by r. -/
theorem isRowValues_of_coefficients (s : Layout n) (w : (certificate s).witness)
    (div : ∀ a,
      let R := decodeRows s w.val
      let cell := R.cellOf a
      divergencePolynomial (CellMesh.decodeBox (meshData s w.val) cell)
        (labelAzimuth s.azimuthOrder (R.labelOf a))
        (R.testField cell (R.labelOf a) (R.testOf a)) = 0)
    (axis : ∀ a,
      let R := decodeRows s w.val
      let cell := R.cellOf a
      let P := R.testField cell (R.labelOf a) (R.testOf a)
      (CellMesh.decodeBox (meshData s w.val) cell).IsAxis →
        (∀ j, axisCoefficient (P 0) j = 0) ∧ (∀ j, axisCoefficient (P 1) j = 0))
    (gram : ∀ cell, ∀ k ∈ (s.mesh.cells cell).tested,
      let R := decodeRows s w.val
      let K := CellMesh.decodeBox (meshData s w.val) cell
      Matrix.PosDef (fun i j : Fin (R.testCount cell k) =>
        ∑ c : Fin 3, polynomialPairing K (R.testField cell k j c) (R.testField cell k i c))) :
    Instance.IsRowValues (CellMesh.decodeMesh s.mesh (meshData s w.val)) (decodeRows s w.val)
      s.azimuthOrder (weightCap s w.val) := by
  let R := decodeRows s w.val
  let box := CellMesh.decodeBox (meshData s w.val)
  have valid (i : Fin n) : IsCellBox (box i) := (mesh_valid s w).box_valid i
  apply isRowValues_of_field_checks
  · intro a p
    let cell := R.cellOf a
    let P := R.testField cell (R.labelOf a) (R.testOf a)
    let m := labelAzimuth s.azimuthOrder (R.labelOf a)
    have h := divergence_at (box cell) m P p
    rw [show divergencePolynomial (box cell) m P = 0 from div a, map_zero] at h
    dsimp only
    unfold RowValues.testValue
    rw [CellRows.deriv_radial _ _ p, CellRows.deriv_vertical _ _ p]
    exact h.symm
  · intro a p
    dsimp only
    intro ha hp
    obtain ⟨h₀,h₁⟩ := axis a ha
    exact ⟨eval_on_axis _ _ (valid _) ha p hp h₀, eval_on_axis _ _ (valid _) ha p hp h₁⟩
  · intro cell k hk
    have e : R.testBlockMatrix box cell k = fun (i j : Fin (R.testCount cell k)) => ∑ c : Fin 3,
        polynomialPairing (box cell) (R.testField cell k j c) (R.testField cell k i c) :=
      funext fun i => funext fun j => testBlockMatrix_entry R box cell (valid cell) k i j
    change (R.testBlockMatrix box cell k).PosDef
    rw [e]
    exact gram cell k hk

end
end AlpogeBuckmaster.Translation.RowFamily
