import Translation.EnergyLeafBasis

namespace AlpogeBuckmaster.Translation.TreeRelationRows
open NumericalCertificates EnergyLeaf Polynomial
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
noncomputable section

/-- Volume and face polynomials in physical monomial coordinates. -/
structure Input (L : CellLayout) where
  volume : BasisTables (L.degCoef + 1)
  face : Fin L.segCount → Tensor ⟨.real, [L.degSide + 2, L.degSide + 2]⟩

structure Input.Matches {L : CellLayout} (t : Input L) : Prop where
  volume : t.volume.Matches L.bases
  face : ∀ s (d i : Fin (L.degSide + 2)), i ≤ d →
    t.face s (pairCoord d i) = (L.segment s).testCoef d i

variable {L : CellLayout} (t : Input L)

def testCoef (s : Fin L.segCount) (d i : ℕ) : ℝ :=
  basisCoefficient (t.face s) d i

theorem testCoef_eq (h : t.Matches) (s : Fin L.segCount) {d i : ℕ}
    (hd : d < L.degSide + 2) (hi : i ≤ d) : testCoef t s d i = (L.segment s).testCoef d i := by
  have hb : i < L.degSide + 2 := hi.trans_lt hd
  simpa only [testCoef, basisCoefficient, dite_eq_left (show d < _ ∧ i < _ from ⟨hd, hb⟩)] using
    h.face s ⟨d, hd⟩ ⟨i, hb⟩ hi

def radialMoment (P : Polynomial ℝ) : ℝ :=
  polyMoment L.box.r₁ L.box.r₂ P

def heightMoment (P : Polynomial ℝ) : ℝ :=
  polyMoment L.box.z₁ L.box.z₂ P

theorem radialMoment_eq (h : IsCellBox L.box) (P : Polynomial ℝ) :
    radialMoment (L := L) P = L.radialInt P.eval :=
  (integral_Icc_eval h.r_order.2.le P).symm

theorem heightMoment_eq (h : IsCellBox L.box) (P : Polynomial ℝ) :
    heightMoment (L := L) P = L.heightInt P.eval :=
  (integral_Icc_eval h.z_order.2.le P).symm

def radialStiff (j i : ℕ) : ℝ :=
  radialMoment (L := L) (lineWeightPoly L.box * (1 - refRPoly L.box ^ 2) *
    (radialPoly t.volume.decode j).derivative * radialPoly t.volume.decode i)

def heightStiff (l i : ℕ) : ℝ :=
  heightMoment (L := L) ((1 - refZPoly L.box ^ 2) *
    (heightPoly t.volume.decode l).derivative * heightPoly t.volume.decode i)

def radialShift (i j : ℕ) : ℝ :=
  radialMoment (L := L) (lineWeightPoly L.box * X * radialPoly t.volume.decode i *
    radialPoly t.volume.decode j)

theorem deriv_radialPoly (B : CellBases) (j : ℕ) (r : ℝ) :
    (radialPoly B j).derivative.eval r = deriv (B.radialPoly j) r := by
  rw [← (radialPoly B j).deriv]
  congr
  funext x
  exact radialPoly_eval B j x

theorem deriv_heightPoly (B : CellBases) (j : ℕ) (z : ℝ) :
    (heightPoly B j).derivative.eval z = deriv (B.heightPoly j) z := by
  rw [← (heightPoly B j).deriv]
  congr
  funext x
  exact heightPoly_eval B j x

theorem radialStiff_eq (hK : IsCellBox L.box) (h : t.Matches)
    {j i : ℕ} (hj : j < L.degCoef + 1) (hi : i < L.degCoef + 1) :
    radialStiff t j i = L.radialStiff j i := by
  rw [radialStiff, radialMoment_eq hK, BasisTables.radialPoly_eq h.volume hj, BasisTables.radialPoly_eq h.volume hi,
    CellLayout.radialStiff]
  simp only [eval_mul, eval_sub, eval_one, eval_pow, lineWeightPoly_eval, refRPoly_eval,
    deriv_radialPoly, radialPoly_eval]

theorem heightStiff_eq (hK : IsCellBox L.box) (h : t.Matches)
    {l i : ℕ} (hl : l < L.degCoef + 1) (hi : i < L.degCoef + 1) :
    heightStiff t l i = L.heightStiff l i := by
  rw [heightStiff, heightMoment_eq hK, BasisTables.heightPoly_eq h.volume hl, BasisTables.heightPoly_eq h.volume hi,
    CellLayout.heightStiff]
  simp only [eval_mul, eval_sub, eval_one, eval_pow, refZPoly_eval, deriv_heightPoly, heightPoly_eval]

theorem radialShift_eq (hK : IsCellBox L.box) (h : t.Matches)
    {i j : ℕ} (hi : i < L.degCoef + 1) (hj : j < L.degCoef + 1) :
    radialShift t i j = L.radialShift i j := by
  rw [radialShift, radialMoment_eq hK, BasisTables.radialPoly_eq h.volume hi, BasisTables.radialPoly_eq h.volume hj,
    CellLayout.radialShift]
  simp only [eval_mul, eval_X, lineWeightPoly_eval, radialPoly_eval]

def radialProductMoment (P : Polynomial ℝ) (j : ℕ) : ℝ :=
  radialMoment (L := L) (P * radialPoly t.volume.decode j)

def heightProductMoment (P : Polynomial ℝ) (j : ℕ) : ℝ :=
  heightMoment (L := L) (P * heightPoly t.volume.decode j)

theorem radialProductMoment_eq (hK : IsCellBox L.box) (h : t.Matches)
    (P : Polynomial ℝ) {j : ℕ} (hj : j < L.degCoef + 1) :
    radialProductMoment t P j = L.radialInt (fun r => P.eval r * L.bases.radialPoly j r) := by
  rw [radialProductMoment, radialMoment_eq hK, BasisTables.radialPoly_eq h.volume hj]
  simp only [eval_mul, radialPoly_eval]

theorem heightProductMoment_eq (hK : IsCellBox L.box) (h : t.Matches)
    (P : Polynomial ℝ) {j : ℕ} (hj : j < L.degCoef + 1) :
    heightProductMoment t P j = L.heightInt (fun z => P.eval z * L.bases.heightPoly j z) := by
  rw [heightProductMoment, heightMoment_eq hK, BasisTables.heightPoly_eq h.volume hj]
  simp only [eval_mul, heightPoly_eval]

def radialBetaPoly (L : CellLayout) (d : ℕ) : Polynomial ℝ :=
  if L.box.r₁ = 0 then X ^ (d + 2) else X ^ d

@[simp] theorem radialBetaPoly_eval (d : ℕ) (x : ℝ) :
    (radialBetaPoly L d).eval x = L.radialBeta d x := by
  by_cases axis : L.box.r₁ = 0 <;> simp [radialBetaPoly, CellLayout.radialBeta, axis]

theorem derivative_eval_of {P : Polynomial ℝ} {f : ℝ → ℝ} (hf : ∀ x, P.eval x = f x) (x : ℝ) :
    P.derivative.eval x = deriv f x := by
  rw [← P.deriv, funext hf]

def faceTestPoly (s : Fin L.segCount) (d : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (d + 1), monomial i (testCoef t s d i)

theorem faceTestPoly_eval (h : t.Matches) (s : Fin L.segCount) (d : Fin (L.degSide + 2)) (x : ℝ) :
    (faceTestPoly t s d).eval x = (L.segment s).test d x := by
  simp only [faceTestPoly, eval_finsetSum, eval_monomial, FaceSegment.test]
  exact Finset.sum_congr rfl fun i hi => by
    rw [testCoef_eq t h s d.isLt (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

def sideTestPoly (e : Fin 4) (d : ℕ) : Polynomial ℝ :=
  if e.val < 2 then heightPoly t.volume.decode d
  else lineWeightPoly L.box * radialPoly t.volume.decode d

theorem sideTestPoly_eval (h : t.Matches) (e : Fin 4) (d : Fin (L.degCoef + 1)) (x : ℝ) :
    (sideTestPoly t e d).eval x = L.sideTest e d x := by
  by_cases hr : e.val < 2
  · simp [sideTestPoly, CellLayout.sideTest, hr, BasisTables.heightPoly_eq h.volume d.isLt]
  · simp [sideTestPoly, CellLayout.sideTest, hr, BasisTables.radialPoly_eq h.volume d.isLt, CellBox.lineWeight]

def segmentTestPair (s : Fin L.segCount) (e : Fin 4) (d k : ℕ) : ℝ :=
  polyMoment (L.segment s).lo (L.segment s).hi (sideTestPoly t e d * faceTestPoly t s k)

theorem segmentTestPair_eq (h : t.Matches) {s : Fin L.segCount} (hs : IsFaceSegment (L.segment s))
    (e : Fin 4) (d : Fin (L.degCoef + 1)) (k : Fin (L.degSide + 2)) :
    segmentTestPair t s e d k = L.segmentTestPair s (L.sideTest e d) k := by
  rw [segmentTestPair, ← integral_Icc_eval hs.lo_lt_hi.le, CellLayout.segmentTestPair]
  simp only [eval_mul, sideTestPoly_eval t h e d, faceTestPoly_eval t h s k]

end
end AlpogeBuckmaster.Translation.TreeRelationRows
