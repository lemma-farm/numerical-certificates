import Translation.AssemblyRowFunctionalNativeFacesPower
import Translation.AssemblyRowFunctionalNativeFacesContract
import Translation.AssemblyRowOwnFaces
import Translation.WeightDerivativeMaximum
import Translation.WeightEnclosureReductionPrograms
import Translation.TreeCandidateProgramTools

namespace AlpogeBuckmaster.Translation.AssemblyRows
open NumericalCertificates RealNode ComplexNode Polynomial
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open CellReductionCredit (ScalarMap scalarAt scalarAt_eval constant)
open CellReductionPivot EnergyLeaf
open CellPolynomials (C0)
open TreeCandidate.Program (readTuple)
open private maxRows from Certificate.WeightDerivativeMaximum
open private max_formula from Translation.WeightDerivativeMaximum
open private faceTestPoly stripAxis from Translation.AssemblyRowOwnFaces
noncomputable section

private def maximum (a b : ScalarMap P) : ScalarMap P := (a.pairMaps b).pipeMaps maxRows

private theorem maximum_eval (a b : ScalarMap P) (w : Tensor P) :
    scalarAt (maximum a b) w = max (scalarAt a w) (scalarAt b w) := by
  unfold maximum scalarAt
  rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, scalarAt_eval a w, scalarAt_eval b w]
  change (∑ _ : Coord [], ∑ _ : Coord [],
      (scalarAt a w + scalarAt b w + Real.sqrt ((scalarAt a w - scalarAt b w)^2))/2) = _
  simp [Coord, max_formula]
  rfl

private def minimum (a b : ScalarMap P) : ScalarMap P := binary .sub (binary .add a b) (maximum a b)

private theorem minimum_eval (a b : ScalarMap P) (w : Tensor P) :
    scalarAt (minimum a b) w = min (scalarAt a w) (scalarAt b w) := by
  simp only [minimum, binary_eval, Arithmetic.scalar, maximum_eval]
  rcases le_total (scalarAt a w) (scalarAt b w) with h | h
  · rw [max_eq_right h, min_eq_left h]
    ring
  · rw [max_eq_left h, min_eq_right h]
    ring

/-- These eight scalar views are projections of the shared cell and face geometry. -/
structure RowFaceGeometry (P : TensorTy) where
  radial : Bool
  r₁ : ScalarMap P
  r₂ : ScalarMap P
  z₁ : ScalarMap P
  z₂ : ScalarMap P
  level : ScalarMap P
  other : ScalarMap P
  lo : ScalarMap P
  hi : ScalarMap P

structure RowFaceGeometry.Matches (g : RowFaceGeometry P) (w : Tensor P) (K : CellBox) (S : FaceSegment) : Prop where
  radial : g.radial = S.radial
  r₁ : scalarAt g.r₁ w = K.r₁
  r₂ : scalarAt g.r₂ w = K.r₂
  z₁ : scalarAt g.z₁ w = K.z₁
  z₂ : scalarAt g.z₂ w = K.z₂
  level : scalarAt g.level w = S.level
  other : scalarAt g.other w = S.other
  lo : scalarAt g.lo w = S.lo
  hi : scalarAt g.hi w = S.hi

private def stripPower (g : RowFaceGeometry P) (lo hi : ScalarMap P) (i : ℕ) : Poly P :=
  let inv := binary .div (constant 1) (binary .sub g.level g.other)
  let slope := binary .div (binary .mul (constant i) (constant 2)) (binary .sub hi lo)
  (Poly.single 0 inv).mul (referencePowerView lo hi i) ++
    (((Poly.single 1 inv) ++ (Poly.single 0 (binary .mul (binary .sub (constant 0) g.other) inv))).mul
      ((Poly.single 0 slope).mul (referencePowerView lo hi (i-1))))

private theorem stripPower_eq (g : RowFaceGeometry P) (lo hi : ScalarMap P) (i : ℕ) (w : Tensor P)
    (K : CellBox) (S : FaceSegment) (h : g.Matches w K S) (a b : ℝ)
    (ha : scalarAt lo w = a) (hb : scalarAt hi w = b) :
    let R := (C 2 * X - C a - C b) * C (b-a)⁻¹
    (stripPower g lo hi i).decode w = stripAxis S (R ^ i) (C ((i : ℝ) * 2 / (b-a)) * R ^ (i-1)) := by
  simp only [stripPower, Poly.decode_append, Poly.decode_mul, Poly.decode_single, referencePowerView_eq,
    binary_eval, Arithmetic.scalar, CellReductionCredit.constant_eval, Int.cast_natCast, Int.cast_zero,
    Int.cast_one, Int.cast_ofNat, ha, hb, h.level, h.other, stripAxis,
    ← C_mul_X_pow_eq_monomial, pow_zero, pow_one, mul_one, div_eq_mul_inv, one_mul]
  simp only [map_mul, map_sub, map_zero]
  ring

private def normalMoment (g : RowFaceGeometry P) (lo hi : ScalarMap P) (i : ℕ) : ScalarMap P :=
  (stripPower g lo hi i).moment (minimum g.level g.other) (maximum g.level g.other)

private def tangentMoment (g : RowFaceGeometry P) (lo hi : ScalarMap P) (face : Poly P) (i : ℕ) :
    ScalarMap P :=
  ((referencePowerView lo hi i).mul face).moment g.lo (maximum g.lo g.hi)

private theorem normalMoment_eq (g : RowFaceGeometry P) (lo hi : ScalarMap P) (i : ℕ) (w : Tensor P)
    (K : CellBox) (S : FaceSegment) (h : g.Matches w K S) (a b : ℝ)
    (ha : scalarAt lo w = a) (hb : scalarAt hi w = b) :
    let R := (C 2 * X - C a - C b) * C (b-a)⁻¹
    scalarAt (normalMoment g lo hi i) w =
      edgeMoment (min S.level S.other) (max S.level S.other)
        (stripAxis S (R ^ i) (C ((i : ℝ) * 2 / (b-a)) * R ^ (i-1))) := by
  have ordered : scalarAt (minimum g.level g.other) w ≤ scalarAt (maximum g.level g.other) w := by
    rw [minimum_eval, maximum_eval]
    exact min_le_max
  rw [normalMoment, Poly.moment_eq _ _ _ _ ordered, minimum_eval, maximum_eval, h.level, h.other,
    stripPower_eq g lo hi i w K S h a b ha hb]
  simp [edgeMoment]

private theorem tangentMoment_eq (g : RowFaceGeometry P) (lo hi : ScalarMap P) (face : Poly P)
    (i : ℕ) (w : Tensor P) (K : CellBox) (S : FaceSegment) (h : g.Matches w K S)
    (a b : ℝ) (ha : scalarAt lo w = a) (hb : scalarAt hi w = b) (df : ℕ)
    (hf : face.decode w = faceTestPoly S df) :
    let R := (C 2 * X - C a - C b) * C (b-a)⁻¹
    scalarAt (tangentMoment g lo hi face i) w = edgeMoment S.lo S.hi (R ^ i * faceTestPoly S df) := by
  have ordered : scalarAt g.lo w ≤ scalarAt (maximum g.lo g.hi) w := by
    rw [maximum_eval]
    exact le_max_left ..
  rw [tangentMoment, Poly.moment_eq _ _ _ _ ordered, Poly.decode_mul, referencePowerView_eq,
    ha, hb, hf, maximum_eval, h.lo, h.hi]
  by_cases h' : S.lo ≤ S.hi
  · simp [edgeMoment, h']
  · simp [edgeMoment, h', max_eq_left (le_of_not_ge h'), polyMoment, powerMoment]

private def radialMoment (g : RowFaceGeometry P) (face : Poly P) (i : ℕ) : ScalarMap P :=
  if g.radial then normalMoment g g.r₁ g.r₂ i else tangentMoment g g.r₁ g.r₂ face i

private def heightMoment (g : RowFaceGeometry P) (face : Poly P) (i : ℕ) : ScalarMap P :=
  if g.radial then tangentMoment g g.z₁ g.z₂ face i else normalMoment g g.z₁ g.z₂ i

private def factor (g : RowFaceGeometry P) (pressure : Bool) : ScalarMap P :=
  binary .mul (constant (if pressure then 1 else -1)) (if g.radial then g.level else constant 1)

/-- The segment test, all walls and the selected complex test coefficients
read the same packed parent. Face orientation and row kind are static. -/
def nativeFaceRow (g : RowFaceGeometry P) (face : Poly P)
    (test : TensorMap [P] [CMat (d+1) (d+1)]) (pressure : Bool) : TensorMap [P] [C0] :=
  ((test.pairMaps ((WeightEnclosure.Cumulative.scalarVector (d+1) (fun i => radialMoment g face i.val)).pairMaps
    (WeightEnclosure.Cumulative.scalarVector (d+1) (fun i => heightMoment g face i.val)))).pairMaps
    (factor g pressure)).pipeMaps (faceRowContract d)

private theorem radialMoment_eq (g : RowFaceGeometry P) (face : Poly P) (i : ℕ) (w : Tensor P)
    (K : CellBox) (S : FaceSegment) (h : g.Matches w K S) (df : ℕ) (hf : face.decode w = faceTestPoly S df) :
    scalarAt (radialMoment g face i) w = if S.radial then
      edgeMoment (min S.level S.other) (max S.level S.other)
        (stripAxis S (referenceRadial K i) (referenceRadialSlope K i))
      else edgeMoment S.lo S.hi (referenceRadial K i * faceTestPoly S df) := by
  unfold radialMoment
  rw [h.radial]
  cases hr : S.radial
  · simp only [Bool.false_eq_true, ite_false]
    exact tangentMoment_eq g g.r₁ g.r₂ face i w K S h K.r₁ K.r₂ h.r₁ h.r₂ df hf
  · simp only [ite_true]
    exact normalMoment_eq g g.r₁ g.r₂ i w K S h K.r₁ K.r₂ h.r₁ h.r₂

private theorem heightMoment_eq (g : RowFaceGeometry P) (face : Poly P) (i : ℕ) (w : Tensor P)
    (K : CellBox) (S : FaceSegment) (h : g.Matches w K S) (df : ℕ) (hf : face.decode w = faceTestPoly S df) :
    scalarAt (heightMoment g face i) w = if S.radial then
      edgeMoment S.lo S.hi (referenceHeight K i * faceTestPoly S df)
      else edgeMoment (min S.level S.other) (max S.level S.other)
        (stripAxis S (referenceHeight K i) (referenceHeightSlope K i)) := by
  unfold heightMoment
  rw [h.radial]
  cases hr : S.radial
  · simp only [Bool.false_eq_true, ite_false]
    exact normalMoment_eq g g.z₁ g.z₂ i w K S h K.z₁ K.z₂ h.z₁ h.z₂
  · simp only [ite_true]
    exact tangentMoment_eq g g.z₁ g.z₂ face i w K S h K.z₁ K.z₂ h.z₁ h.z₂ df hf

private theorem factor_eval (g : RowFaceGeometry P) (w : Tensor P) (K : CellBox) (S : FaceSegment)
    (h : g.Matches w K S) (pressure : Bool) :
    scalarAt (factor g pressure) w = (if pressure then 1 else -1) * (if S.radial then S.level else 1) := by
  cases pressure <;> cases hs : S.radial <;>
    simp [factor, Arithmetic.scalar, h.radial, hs, h.level]

private theorem sign_cancel (S : FaceSegment) (pressure : Bool) (v : ℂ) :
    (if pressure then edgeSign S.level S.other else -edgeSign S.level S.other) *
      (if S.radial then (S.level : ℂ) else 1) * starRingEnd ℂ (edgeSign S.level S.other * v) =
    (↑((if pressure then 1 else -1 : ℝ) * (if S.radial then S.level else 1)) : ℂ) *
      starRingEnd ℂ v := by
  cases pressure <;> cases hr : S.radial <;> by_cases h : S.other < S.level <;> simp [edgeSign, h]

/-- The compiled side row is exact for either orientation, including the
radial surface factor. The strip's two edge signs cancel before contraction. -/
theorem nativeFaceRow_eq (g : RowFaceGeometry P) (face : Poly P)
    (test : TensorMap [P] [CMat (d+1) (d+1)]) (pressure : Bool) (w : Tensor P)
    (K : CellBox) (S : FaceSegment) (h : g.Matches w K S) (df : ℕ)
    (hf : face.decode w = faceTestPoly S df) (o : Coord []) :
    ((nativeFaceRow g face test pressure).eval (.cons w .nil)).get .here o =
      (if pressure then edgeSign S.level S.other else -edgeSign S.level S.other) *
      (if S.radial then (S.level : ℂ) else 1) * starRingEnd ℂ (finiteSideTestMoment K S
        ⟨d, fun i j => ((test.eval (.cons w .nil)).get .here) (pairCoord i j)⟩ df) := by
  unfold nativeFaceRow
  rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pairMaps_eval, TensorMap.pairMaps_eval,
    WeightEnclosure.Cumulative.scalarVector_eval _ _ _ _ (fun i => scalarAt_eval (radialMoment g face i.val) w),
    WeightEnclosure.Cumulative.scalarVector_eval _ _ _ _ (fun i => scalarAt_eval (heightMoment g face i.val) w),
    scalarAt_eval (factor g pressure) w]
  rw [readTuple test w]
  simp only [Tuple.append, Tuple.get]
  rw [faceRowContract_eval (TreeCandidate.Program.read test w)
    (fun i => scalarAt (radialMoment g face i.val) w)
    (fun i => scalarAt (heightMoment g face i.val) w) (scalarAt (factor g pressure) w) o,
    factor_eval g w K S h]
  simp_rw [radialMoment_eq g face _ w K S h df hf, heightMoment_eq g face _ w K S h df hf]
  unfold finiteSideTestMoment
  rw [sign_cancel]
  cases hr : S.radial <;> simp only [Bool.false_eq_true, ite_false, ite_true, separatedMoment,
    map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum, Complex.ofReal_mul]
  all_goals
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

theorem faceTestTable_eq (a : TensorMap [P] [Mat n n]) (w : Tensor P) (S : FaceSegment) (df : ℕ)
    (h : ∀ i < df+1, basisCoefficient ((a.eval (.cons w .nil)).get .here) df i = S.testCoef df i) :
    (Poly.basis a df).decode w = faceTestPoly S df := by
  rw [Poly.basis_eq]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

end
end AlpogeBuckmaster.Translation.AssemblyRows
