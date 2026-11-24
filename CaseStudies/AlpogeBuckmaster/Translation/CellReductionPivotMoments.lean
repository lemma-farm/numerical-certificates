import Translation.CellReductionPivotPolynomial
import Translation.CellReductionPivotRows

namespace AlpogeBuckmaster.Translation.CellReductionPivot
open NumericalCertificates RealNode Polynomial EnergyLeaf
open CellReductionCredit (ScalarMap scalarAt constant)
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
noncomputable section

/-- The finite volume and face coefficient tables and their physical endpoints. -/
structure PolynomialMaps (P : TensorTy) (L : CellLayout) where
  axis : Bool
  radialFace : Fin L.segCount → Bool
  turn : L.modes → ℤ
  r₁ : ScalarMap P
  r₂ : ScalarMap P
  z₁ : ScalarMap P
  z₂ : ScalarMap P
  radial : TensorMap [P] [Mat (L.degCoef+1) (L.degCoef+1)]
  height : TensorMap [P] [Mat (L.degCoef+1) (L.degCoef+1)]
  face : Fin L.segCount → TensorMap [P] [Mat (L.degSide+2) (L.degSide+2)]
  level : Fin L.segCount → ScalarMap P

private def natPower (P : TensorTy) (j : ℕ) : Poly P := Poly.single j (constant 1)

private theorem decode_natPower (j : ℕ) (w : Tensor P) :
    (natPower P j).decode w = X^j := by
  simp [natPower, ← C_mul_X_pow_eq_monomial]

private def refPoly (lo hi : ScalarMap P) : Poly P :=
  Poly.mul (Poly.single 1 (constant 2) ++ (Poly.single 0 lo).neg ++ (Poly.single 0 hi).neg)
    (Poly.single 0 (binary .div (constant 1) (binary .sub hi lo)))

private theorem decode_refPoly (lo hi : ScalarMap P) (w : Tensor P) :
    (refPoly lo hi).decode w =
      (C 2 * X - C (scalarAt lo w) - C (scalarAt hi w)) * C (scalarAt hi w - scalarAt lo w)⁻¹ := by
  simp [refPoly, Arithmetic.scalar, ← C_mul_X_pow_eq_monomial, sub_eq_add_neg, add_assoc]

private def stiffnessWeight (lo hi : ScalarMap P) : Poly P :=
  let r := refPoly lo hi
  natPower P 0 ++ (r.mul r).neg

private theorem decode_stiffnessWeight (lo hi : ScalarMap P) (w : Tensor P) :
    (stiffnessWeight lo hi).decode w = 1 - ((refPoly lo hi).decode w) ^ 2 := by
  simp [stiffnessWeight, decode_natPower, pow_two, sub_eq_add_neg]

private def eigen (shift : ℕ) (lo hi : ScalarMap P) (j : ℕ) : ScalarMap P :=
  binary .mul (constant (j * (j+shift))) (power (binary .div (constant 2) (binary .sub hi lo)) 2)

private theorem eigen_eval (shift : ℕ) (lo hi : ScalarMap P) (j : ℕ) (w : Tensor P) :
    scalarAt (eigen shift lo hi j) w =
      j * (j+shift) * (2 / (scalarAt hi w - scalarAt lo w))^2 := by
  simp [eigen, Arithmetic.scalar]

private def faceEntry (A : TensorMap [P] [Mat q q]) (j i : ℕ) : ScalarMap P :=
  if h : j < q ∧ i < q then entry A ⟨j,h.1⟩ ⟨i,h.2⟩ else constant 0

private theorem faceEntry_eval (A : TensorMap [P] [Mat q q]) (j i : ℕ) (w : Tensor P) :
    scalarAt (faceEntry A j i) w = basisCoefficient ((A.eval (.cons w .nil)).get .here) j i := by
  unfold faceEntry basisCoefficient
  split_ifs <;> simp

def PolynomialMaps.input (a : PolynomialMaps P L) (w : Tensor P) : TreeRelationRows.Input L where
  volume := ⟨(a.radial.eval (.cons w .nil)).get .here, (a.height.eval (.cons w .nil)).get .here⟩
  face s := (a.face s |>.eval (.cons w .nil)).get .here

def PolynomialMaps.rows (a : PolynomialMaps P L) : RowMaps P L :=
  let rad := Poly.basis a.radial
  let zed := Poly.basis a.height
  let weight := natPower P (if a.axis then 1 else 0)
  let beta (i : ℕ) := natPower P (if a.axis then i+2 else i)
  let gamma (i : ℕ) := natPower P i
  let stream (i : ℕ) := natPower P 1 |>.mul (natPower P i)
  let faceLo (s : Fin L.segCount) := if a.radialFace s then a.z₁ else a.r₁
  let faceHi (s : Fin L.segCount) := if a.radialFace s then a.z₂ else a.r₂
  { axis := a.axis
    radial := a.radialFace
    turn := a.turn
    radialStiff := fun j i => binary .div
      ((((weight.mul (stiffnessWeight a.r₁ a.r₂)).mul (rad j).differentiate).mul (rad i)).moment a.r₁ a.r₂)
      (eigen (if a.axis then 2 else 1) a.r₁ a.r₂ j)
    heightStiff := fun j i => binary .div
      ((((stiffnessWeight a.z₁ a.z₂).mul (zed j).differentiate).mul (zed i)).moment a.z₁ a.z₂)
      (eigen 1 a.z₁ a.z₂ j)
    radialShift := fun i j => (((weight.mul (natPower P 1)).mul (rad i)).mul (rad j)).moment a.r₁ a.r₂
    radialBoundary := fun upper i => (beta i).evaluate (if upper then a.r₂ else a.r₁)
    heightBoundary := fun upper i => power (if upper then a.z₂ else a.z₁) i
    radialMoment := fun i j => ((beta i).mul (rad j)).moment a.r₁ a.r₂
    heightMoment := fun i j => ((gamma i).mul (zed j)).moment a.z₁ a.z₂
    radialDerivative := fun i j => ((beta i).differentiate.mul (rad j)).moment a.r₁ a.r₂
    heightDerivative := fun i j => ((gamma i).differentiate.mul (zed j)).moment a.z₁ a.z₂
    axisBoundary := fun i => (stream i).evaluate a.r₂
    axisStiff := fun i j => (((natPower P 1).mul (stream i).differentiate).mul (rad j)).moment a.r₁ a.r₂
    axisMoment := fun i j => ((stream i).mul (rad j)).moment a.r₁ a.r₂
    faceLevel := a.level
    faceCoef := fun s j i => faceEntry (a.face s) j i
    facePair := fun s e i j =>
      let test := if e.val < 2 then zed i else weight.mul (rad i)
      (test.mul (Poly.basis (a.face s) j)).moment (faceLo s) (faceHi s) }

/-- Endpoint values and discrete axis/orientation metadata of the same paper cell. -/
structure PolynomialMaps.Geometry (a : PolynomialMaps P L) (w : Tensor P) : Prop where
  axis : a.axis = true ↔ L.box.r₁ = 0
  radial : ∀ s, a.radialFace s = (L.segment s).radial
  turn : ∀ n, (a.turn n : ℝ) = azimuth L.order n
  r₁ : scalarAt a.r₁ w = L.box.r₁
  r₂ : scalarAt a.r₂ w = L.box.r₂
  z₁ : scalarAt a.z₁ w = L.box.z₁
  z₂ : scalarAt a.z₂ w = L.box.z₂
  level : ∀ s, scalarAt (a.level s) w = (L.segment s).level
  lo : ∀ s, (if a.radialFace s then L.box.z₁ else L.box.r₁) = (L.segment s).lo
  hi : ∀ s, (if a.radialFace s then L.box.z₂ else L.box.r₂) = (L.segment s).hi

theorem PolynomialMaps.rows_match (a : PolynomialMaps P L) (w : Tensor P)
    (h : a.Geometry w) (hK : IsCellBox L.box) (hS : ∀ s, IsFaceSegment (L.segment s)) :
    a.rows.Matches (a.input w) w := by
  have hr : scalarAt a.r₁ w ≤ scalarAt a.r₂ w := h.r₁.trans_le (hK.r_order.2.le.trans_eq h.r₂.symm)
  have hz : scalarAt a.z₁ w ≤ scalarAt a.z₂ w := h.z₁.trans_le (hK.z_order.2.le.trans_eq h.z₂.symm)
  have rb (j : ℕ) : (Poly.basis a.radial j).decode w = radialPoly (a.input w).volume.decode j := by
    rw [Poly.basis_eq]
    rfl
  have zb (j : ℕ) : (Poly.basis a.height j).decode w = heightPoly (a.input w).volume.decode j := by
    rw [Poly.basis_eq]
    rfl
  have weight : (natPower P (if a.axis then 1 else 0)).decode w = lineWeightPoly L.box := by
    rw [decode_natPower]
    by_cases ha : a.axis = true <;> simp [ha, lineWeightPoly, ← h.axis]
  have beta (i : ℕ) : (natPower P (if a.axis then i+2 else i)).decode w = TreeRelationRows.radialBetaPoly L i := by
    simp only [decode_natPower, TreeRelationRows.radialBetaPoly, ← h.axis]
    split_ifs <;> rfl
  have refR : (refPoly a.r₁ a.r₂).decode w = refRPoly L.box := by
    rw [decode_refPoly, h.r₁, h.r₂, refRPoly]
  have refZ : (refPoly a.z₁ a.z₂).decode w = refZPoly L.box := by
    rw [decode_refPoly, h.z₁, h.z₂, refZPoly]
  have rEigen (j : ℕ) : scalarAt (eigen (if a.axis then 2 else 1) a.r₁ a.r₂ j) w = radialEigen L.box j := by
    simp only [eigen_eval, h.r₁, h.r₂, radialEigen, ← h.axis]
    split_ifs <;> norm_num
  have zEigen (j : ℕ) : scalarAt (eigen 1 a.z₁ a.z₂ j) w = heightEigen L.box j := by
    rw [eigen_eval, h.z₁, h.z₂, heightEigen]
    norm_num
  constructor
  · exact h.axis
  · exact h.radial
  · exact h.turn
  · intro j i
    simp only [PolynomialMaps.rows, binary_eval, Arithmetic.scalar, Poly.moment_eq _ _ _ w hr,
      Poly.decode_mul, Poly.decode_derivative, weight, decode_stiffnessWeight, refR,
      rb, rEigen, h.r₁, h.r₂, TreeRelationRows.radialStiff, TreeRelationRows.radialMoment]
  · intro j i
    simp only [PolynomialMaps.rows, binary_eval, Arithmetic.scalar, Poly.moment_eq _ _ _ w hz,
      Poly.decode_mul, Poly.decode_derivative, decode_stiffnessWeight, refZ, zb,
      zEigen, h.z₁, h.z₂, TreeRelationRows.heightStiff, TreeRelationRows.heightMoment]
  · intro i j
    simp only [PolynomialMaps.rows, Poly.moment_eq _ _ _ w hr, Poly.decode_mul,
      weight, rb, decode_natPower, pow_one, h.r₁, h.r₂, TreeRelationRows.radialShift, TreeRelationRows.radialMoment]
  · intro hi i
    cases hi <;> simp [PolynomialMaps.rows, beta, h.r₁, h.r₂]
  · intro hi i
    cases hi <;> simp [PolynomialMaps.rows, h.z₁, h.z₂]
  · intro i j
    simp only [PolynomialMaps.rows, Poly.moment_eq _ _ _ w hr, Poly.decode_mul, beta, rb,
      h.r₁, h.r₂, TreeRelationRows.radialProductMoment, TreeRelationRows.radialMoment]
  · intro i j
    simp only [PolynomialMaps.rows, Poly.moment_eq _ _ _ w hz, Poly.decode_mul, decode_natPower, zb,
      h.z₁, h.z₂, TreeRelationRows.heightProductMoment, TreeRelationRows.heightMoment]
  · intro i j
    simp only [PolynomialMaps.rows, Poly.moment_eq _ _ _ w hr, Poly.decode_mul, Poly.decode_derivative, beta, rb,
      h.r₁, h.r₂, TreeRelationRows.radialProductMoment, TreeRelationRows.radialMoment]
  · intro i j
    simp only [PolynomialMaps.rows, Poly.moment_eq _ _ _ w hz, Poly.decode_mul, Poly.decode_derivative,
      decode_natPower, zb, h.z₁, h.z₂, TreeRelationRows.heightProductMoment, TreeRelationRows.heightMoment]
  · intro i
    simp only [PolynomialMaps.rows, Poly.evaluate_eq, Poly.decode_mul, decode_natPower, pow_one, h.r₂]
  · intro i j
    simp only [PolynomialMaps.rows, Poly.moment_eq _ _ _ w hr, Poly.decode_mul, Poly.decode_derivative,
      decode_natPower, pow_one, rb, h.r₁, h.r₂, TreeRelationRows.radialProductMoment, TreeRelationRows.radialMoment]
  · intro i j
    simp only [PolynomialMaps.rows, Poly.moment_eq _ _ _ w hr, Poly.decode_mul, decode_natPower,
      pow_one, rb, h.r₁, h.r₂, TreeRelationRows.radialProductMoment, TreeRelationRows.radialMoment]
  · exact h.level
  · intro s j i
    exact faceEntry_eval _ _ _ _
  · intro s e i j
    let lo := if a.radialFace s then a.z₁ else a.r₁
    let hi := if a.radialFace s then a.z₂ else a.r₂
    have hlo : scalarAt lo w = (L.segment s).lo := by
      cases hd : a.radialFace s <;> simpa [lo, hd, h.r₁, h.z₁] using h.lo s
    have hhi : scalarAt hi w = (L.segment s).hi := by
      cases hd : a.radialFace s <;> simpa [hi, hd, h.r₂, h.z₂] using h.hi s
    have hlt : scalarAt lo w ≤ scalarAt hi w := hlo.trans_le ((hS s).lo_lt_hi.le.trans_eq hhi.symm)
    have face : (Poly.basis (a.face s) j).decode w = TreeRelationRows.faceTestPoly (a.input w) s j := by
      rw [Poly.basis_eq]
      rfl
    change scalarAt (Poly.moment (Poly.mul _ _) lo hi) w = _
    rw [Poly.moment_eq _ _ _ w hlt, hlo, hhi, Poly.decode_mul, face, TreeRelationRows.segmentTestPair]
    by_cases he : e.val < 2 <;> simp [he, TreeRelationRows.sideTestPoly, zb, rb, weight]

end
end AlpogeBuckmaster.Translation.CellReductionPivot
