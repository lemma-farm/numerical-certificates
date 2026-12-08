import Translation.AssemblyRowFunctionalNativeOwnMoments
import Translation.AssemblyRowFunctionalNativeFacesPower
import Translation.AssemblyRowOwnVolume
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.AssemblyRows
open NumericalCertificates RealNode ComplexNode Polynomial
open TreeCandidate.Program (Values read)
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula Breakdown.CertCell.CellCalculus
open CellReductionCredit (ScalarMap scalarAt constant)
open CellReductionPivot (Poly binary Arithmetic)
open EnergyLeaf
open private turnEntry from Translation.AssemblyRowOwnVolume
noncomputable section

/-- The volume row uses exactly the same wall and physical basis projections
as the cell energy replay. -/
structure OwnVolumeViews (P : TensorTy) (count : ℕ) where
  radial : Values P (Mat count count)
  height : Values P (Mat count count)
  r₁ : ScalarMap P
  r₂ : ScalarMap P
  z₁ : ScalarMap P
  z₂ : ScalarMap P

def OwnVolumeViews.box (v : OwnVolumeViews P count) (w : Tensor P) : CellBox :=
  ⟨scalarAt v.r₁ w, scalarAt v.r₂ w, scalarAt v.z₁ w, scalarAt v.z₂ w⟩

def OwnVolumeViews.bases (v : OwnVolumeViews P count) (w : Tensor P) : CellBases :=
  (⟨read v.radial w, read v.height w⟩ : BasisTables count).decode

private theorem radialBasisView_eq (v : OwnVolumeViews P count) (w : Tensor P) (j : ℕ) :
    (Poly.basis v.radial j).decode w = radialPoly (v.bases w) j :=
  Poly.basis_eq v.radial w j

private theorem heightBasisView_eq (v : OwnVolumeViews P count) (w : Tensor P) (j : ℕ) :
    (Poly.basis v.height j).decode w = heightPoly (v.bases w) j :=
  Poly.basis_eq v.height w j

private def physicalMonomial (P : TensorTy) (n : ℕ) : Poly P := Poly.single n (constant 1)

private theorem physicalMonomial_eq (n : ℕ) (w : Tensor P) :
    (physicalMonomial P n).decode w = X ^ n := by
  simp [physicalMonomial, ← C_mul_X_pow_eq_monomial]

private def halfMap : ScalarMap P := binary .div (constant 1) (constant 2)

private theorem halfMap_eq (w : Tensor P) : scalarAt (halfMap : ScalarMap P) w = 1 / 2 := by
  simp [halfMap, Arithmetic.scalar]

private def referenceSlopeView (lo hi : ScalarMap P) (n : ℕ) : Poly P :=
  (Poly.single 0 (binary .div (binary .mul (constant n) (constant 2)) (binary .sub hi lo))).mul
    (referencePowerView lo hi (n - 1))

private theorem radialReferenceView_eq (v : OwnVolumeViews P count) (w : Tensor P) (n : ℕ) :
    (referencePowerView v.r₁ v.r₂ n).decode w = referenceRadial (v.box w) n := by
  simp only [referencePowerView_eq, referenceRadial, refRPoly, OwnVolumeViews.box]

private theorem heightReferenceView_eq (v : OwnVolumeViews P count) (w : Tensor P) (n : ℕ) :
    (referencePowerView v.z₁ v.z₂ n).decode w = referenceHeight (v.box w) n := by
  simp only [referencePowerView_eq, referenceHeight, refZPoly, OwnVolumeViews.box]

private theorem radialSlopeView_eq (v : OwnVolumeViews P count) (w : Tensor P) (n : ℕ) :
    (referenceSlopeView v.r₁ v.r₂ n).decode w = referenceRadialSlope (v.box w) n := by
  simp [referenceSlopeView, radialReferenceView_eq, referenceRadialSlope, OwnVolumeViews.box,
    Arithmetic.scalar]

private theorem heightSlopeView_eq (v : OwnVolumeViews P count) (w : Tensor P) (n : ℕ) :
    (referenceSlopeView v.z₁ v.z₂ n).decode w = referenceHeightSlope (v.box w) n := by
  simp [referenceSlopeView, heightReferenceView_eq, referenceHeightSlope, OwnVolumeViews.box,
    Arithmetic.scalar]

/-- Pair a reference test with both physical basis polynomials and separate
physical weights. This is also the coupling row's basic contraction. -/
def OwnVolumeViews.pair (v : OwnVolumeViews P count) (test : Values P (CMat (d+1) (d+1)))
    (j l : ℕ) (radial height : Poly P) : RowComplexMap P :=
  rowMomentView test v.r₁ v.r₂ v.z₁ v.z₂
    (fun i => ((Poly.basis v.radial j).mul radial).mul (referencePowerView v.r₁ v.r₂ i.val))
    (fun q => ((Poly.basis v.height l).mul height).mul (referencePowerView v.z₁ v.z₂ q.val))

theorem OwnVolumeViews.pair_eval (v : OwnVolumeViews P count) (test : Values P (CMat (d+1) (d+1)))
    (j l : ℕ) (radial height : Poly P) (w : Tensor P) (valid : IsCellBox (v.box w)) :
    rowComplexAt (v.pair test j l radial height) w =
      ownTestPair (v.box w) (v.bases w) j l (rowTestPolynomial test w) (radial.decode w) (height.decode w) := by
  unfold OwnVolumeViews.pair ownTestPair
  rw [rowMomentView_eval _ _ _ _ _ _ _ _ valid.r_order.2.le valid.z_order.2.le]
  simp only [Poly.decode_mul, radialBasisView_eq, heightBasisView_eq, radialReferenceView_eq,
    heightReferenceView_eq, OwnVolumeViews.box]

def OwnVolumeViews.velocity (v : OwnVolumeViews P count) (test : Values P (CMat (d+1) (d+1)))
    (frequency : ScalarMap P) (j l : ℕ) : RowComplexMap P :=
  rowMulMap (rowPairMap halfMap frequency) (v.pair test j l (physicalMonomial P 1) (physicalMonomial P 0))

theorem OwnVolumeViews.velocity_eval (v : OwnVolumeViews P count) (test : Values P (CMat (d+1) (d+1)))
    (frequency : ScalarMap P) (j l : ℕ) (w : Tensor P) (L : CellLayout)
    (hK : v.box w = L.box) (hB : v.bases w = L.bases) (valid : IsCellBox L.box) :
    rowComplexAt (v.velocity test frequency j l) w =
      finiteOwnVelocityRow L (scalarAt frequency w) (rowTestPolynomial test w) j l := by
  have hv : IsCellBox (v.box w) := by simpa only [hK] using valid
  simp only [OwnVolumeViews.velocity, rowBinaryMap_eval, ite_true, rowPairMap_eval, halfMap_eq,
    OwnVolumeViews.pair_eval _ _ _ _ _ _ w hv, physicalMonomial_eq, hK, hB, pow_one, pow_zero,
    finiteOwnVelocityRow]
  congr 1
  apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]

private def strR (v : OwnVolumeViews P count) (test : Values P (CMat (d+1) (d+1)))
    (j l : ℕ) : RowComplexMap P :=
  rowMomentView test v.r₁ v.r₂ v.z₁ v.z₂
    (fun i => ((Poly.basis v.radial j).mul (physicalMonomial P 1)).mul
      (referenceSlopeView v.r₁ v.r₂ i.val ++
        (((Poly.single 0 halfMap).mul (physicalMonomial P 1)).mul (referencePowerView v.r₁ v.r₂ i.val))))
    (fun q => (Poly.basis v.height l).mul (referencePowerView v.z₁ v.z₂ q.val))

private def strZ (v : OwnVolumeViews P count) (test : Values P (CMat (d+1) (d+1)))
    (j l : ℕ) : RowComplexMap P :=
  rowMomentView test v.r₁ v.r₂ v.z₁ v.z₂
    (fun i => ((Poly.basis v.radial j).mul (physicalMonomial P 1)).mul (referencePowerView v.r₁ v.r₂ i.val))
    (fun q => (Poly.basis v.height l).mul
      (referenceSlopeView v.z₁ v.z₂ q.val ++
        (((Poly.single 0 halfMap).mul (physicalMonomial P 1)).mul (referencePowerView v.z₁ v.z₂ q.val))))

private def turnMap (k : ScalarMap P) (a c : Fin 3) : RowComplexMap P :=
  rowPairMap (constant (if a = 0 ∧ c = 1 then -1 else if a = 1 ∧ c = 0 then 1 else 0))
    (if a = c then k else constant 0)

private theorem turnMap_eval (k : ScalarMap P) (a c : Fin 3) (w : Tensor P) :
    rowComplexAt (turnMap k a c) w = turnEntry (scalarAt k w) a c := by
  fin_cases a <;> fin_cases c <;>
    apply Complex.ext <;> norm_num [turnMap, turnEntry, Complex.mul_re, Complex.mul_im]

/-- Compile the strain term in each physical direction. The angular branch
uses moments of weight one because the cylindrical radius cancels. -/
def OwnVolumeViews.strain (v : OwnVolumeViews P count)
    (test : Fin 3 → Values P (CMat (d+1) (d+1))) (azimuth : ScalarMap P)
    (a b : Fin 3) (j l : ℕ) : RowComplexMap P :=
  if b = 0 then strR v (test a) j l
  else if b = 2 then strZ v (test a) j l
  else rowFiniteSum (List.ofFn fun c : Fin 3 => rowMulMap (rowConjugateMap (turnMap azimuth a c))
    (v.pair (test c) j l (physicalMonomial P 0) (physicalMonomial P 0)))

theorem OwnVolumeViews.strain_eval (v : OwnVolumeViews P count)
    (test : Fin 3 → Values P (CMat (d+1) (d+1))) (azimuth : ScalarMap P)
    (a b : Fin 3) (j l : ℕ) (w : Tensor P) (L : CellLayout)
    (hK : v.box w = L.box) (hB : v.bases w = L.bases) (valid : IsCellBox L.box) :
    rowComplexAt (v.strain test azimuth a b j l) w =
      finiteOwnStrainRow L (scalarAt azimuth w) (fun c => rowTestPolynomial (test c) w) a b j l := by
  have hv : IsCellBox (v.box w) := by simpa only [hK] using valid
  unfold OwnVolumeViews.strain finiteOwnStrainRow
  split_ifs
  · unfold strR
    rw [rowMomentView_eval _ _ _ _ _ _ _ _ hv.r_order.2.le hv.z_order.2.le]
    simp only [Poly.decode_mul, Poly.decode_append, Poly.decode_single, halfMap_eq, monomial_zero_left,
      radialBasisView_eq, heightBasisView_eq, physicalMonomial_eq, pow_one, radialReferenceView_eq,
      heightReferenceView_eq, radialSlopeView_eq, ← hK, ← hB, OwnVolumeViews.box]
  · unfold strZ
    rw [rowMomentView_eval _ _ _ _ _ _ _ _ hv.r_order.2.le hv.z_order.2.le]
    simp only [Poly.decode_mul, Poly.decode_append, Poly.decode_single, halfMap_eq, monomial_zero_left,
      radialBasisView_eq, heightBasisView_eq, physicalMonomial_eq, pow_one, radialReferenceView_eq,
      heightReferenceView_eq, heightSlopeView_eq, ← hK, ← hB, OwnVolumeViews.box]
  · simp only [finiteAngularRow, rowFiniteSum_eval, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
      rowBinaryMap_eval, ite_true, rowConjugateMap_eval, turnMap_eval,
      OwnVolumeViews.pair_eval _ _ _ _ _ _ w hv, physicalMonomial_eq, pow_zero, hK, hB]

end
end AlpogeBuckmaster.Translation.AssemblyRows
