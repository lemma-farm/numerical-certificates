import Translation.AssemblyRowFunctionalNativeTest
import Translation.AssemblyRowCrossCoefficients
import Auxiliary.TreeGaugeKernel

namespace AlpogeBuckmaster.Translation.AssemblyRows
open Breakdown.CertCell Breakdown.CertCell.Assembly Breakdown.CertCell.CellCalculus
open Breakdown.CellCert.CellAnalysis
open NumericalCertificates ComplexNode Polynomial
noncomputable section

private def refAxis (lo hi : ℝ) : Polynomial ℂ :=
  (C 2 * X - C (lo : ℂ) - C (hi : ℂ)) * C (((hi - lo)⁻¹ : ℝ) : ℂ)

private theorem refAxis_eval (lo hi x : ℝ) :
    (refAxis lo hi).eval (x : ℂ) = (((2*x-lo-hi)/(hi-lo) : ℝ) : ℂ) := by
  simp [refAxis, eval_mul, eval_sub, div_eq_mul_inv]

private theorem refAxis_degree (lo hi : ℝ) : (refAxis lo hi).natDegree ≤ 1 := by
  unfold refAxis
  apply (natDegree_mul_le.trans _)
  simp only [natDegree_C, add_zero]
  have hX : (C (2 : ℂ) * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
  have h₁ : (C 2 * X - C (lo : ℂ)).natDegree ≤ 1 := by
    simpa only [max_self] using natDegree_sub_le_of_le (n := 1) hX (by simp)
  simpa only [max_self] using natDegree_sub_le_of_le (n := 1) h₁ (by simp)

private theorem refAxisPower_eval (lo hi x : ℝ) (q i : ℕ) (h : i ≤ q) :
    ∑ u ∈ Finset.range (q + 1), ((refAxis lo hi) ^ i).coeff u * (x : ℂ)^u =
      ((((2*x-lo-hi)/(hi-lo) : ℝ) : ℂ))^i := by
  rw [← Polynomial.eval_eq_sum_range', Polynomial.eval_pow, refAxis_eval]
  have hd : ((refAxis lo hi)^i).natDegree ≤ i := by
    simpa only [Nat.mul_one] using natDegree_pow_le_of_le i (refAxis_degree lo hi)
  omega

/-- Each forbidden coefficient must vanish in its stored reference-coordinate table. -/
def testShapeTable (P : CellPoly) (radial vertical : ℕ) : Tensor (CMat (P.deg + 1) (P.deg + 1)) :=
  fun o => if radial < (o 0).val ∨ vertical < (o 1).val then P.coef (o 0) (o 1) else 0

private theorem physical_shape_of_test (P : CellPoly) (box : CellBox) (radial vertical : ℕ)
    (h : TreeGauge.EntriesVanish (testShapeTable P radial vertical)) :
    ∃ c : ℕ → ℕ → ℂ, ∀ p : ℝ × ℝ,
      P.eval box p = ∑ i ∈ Finset.range (radial+1), ∑ j ∈ Finset.range (vertical+1),
        c i j * (p.1 : ℂ)^i * (p.2 : ℂ)^j := by
  let rc i := (refAxis box.r₁ box.r₂)^i
  let zc j := (refAxis box.z₁ box.z₂)^j
  let f (q : Fin (P.deg+1) × Fin (P.deg+1)) (ij : ℕ × ℕ) :=
    P.coef q.1 q.2 * (rc q.1.val).coeff ij.1 * (zc q.2.val).coeff ij.2
  refine ⟨fun i j => ∑ q, f q (i,j), fun p => ?_⟩
  let s := Finset.range (radial+1) ×ˢ Finset.range (vertical+1)
  let term (q : Fin (P.deg+1) × Fin (P.deg+1)) (ij : ℕ × ℕ) :=
    f q ij * (p.1 : ℂ)^ij.1 * (p.2 : ℂ)^ij.2
  calc
    _ = ∑ q : Fin (P.deg+1) × Fin (P.deg+1), ∑ ij ∈ s, term q ij := by
      rw [CellPoly.eval, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases e : radial < i.val ∨ vertical < j.val
      · have hz := h.at i j
        change (if radial < i.val ∨ vertical < j.val then P.coef i j else 0) = 0 at hz
        simp [e] at hz
        simp [term, f, hz]
      · have hi : i.val ≤ radial := by omega
        have hj : j.val ≤ vertical := by omega
        have er : (box.refR p.1 : ℂ)^i.val =
            ∑ u ∈ Finset.range (radial+1), (rc i.val).coeff u * (p.1 : ℂ)^u :=
          (refAxisPower_eval box.r₁ box.r₂ p.1 radial i.val hi).symm
        have ez : (box.refZ p.2 : ℂ)^j.val =
            ∑ v ∈ Finset.range (vertical+1), (zc j.val).coeff v * (p.2 : ℂ)^v :=
          (refAxisPower_eval box.z₁ box.z₂ p.2 vertical j.val hj).symm
        rw [er, ez, Finset.mul_sum (Finset.range (radial+1)) _ (P.coef i j),
          Finset.sum_mul, Finset.sum_product]
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        dsimp [term, f]
        ring
    _ = ∑ ij ∈ s, ∑ q, term q ij := Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_product]
      simp only [term, Finset.sum_mul]

variable {F : Type} {D : CellLayerData k F nE nM} {R : CellCalculusEntry D}

abbrev rowSideDegree (A : AssemblyEntry D R) (K : Fin D.mesh.count) (i : Fin (A.blocks K).rowCount) :=
  ((R.layouts K).layout ((A.blocks K).rowLabel i)).degSide

/-- This checks the assembly row's actual test polynomial against its resolved mode layout. -/
def TestShapeChecks (A : AssemblyEntry D R) : Prop :=
  ∀ K i (a : Fin 3), TreeGauge.EntriesVanish
    (testShapeTable (rowTestPoly D K (A.blocks K) i a)
      (if a = 2 then rowSideDegree A K i - 1 else rowSideDegree A K i)
      (if a = 0 then rowSideDegree A K i - 1 else rowSideDegree A K i))

/-- The test geometry for all rows of the assembly entry. -/
def NativeTestGeometry (A : AssemblyEntry D R) : Prop :=
  ∀ (K : Fin D.mesh.count) (i : Fin (A.blocks K).rowCount),
    IsTestSolenoidal (D.mesh.box K) (labelAzimuth D.azimuthOrder ((A.blocks K).rowLabel i) : ℝ) (rowTestPoly D K (A.blocks K) i) ∧
    IsAxisRegularTest (D.mesh.box K) (labelAzimuth D.azimuthOrder ((A.blocks K).rowLabel i) : ℝ) (rowTestPoly D K (A.blocks K) i) ∧
    IsTestOfShape (D.mesh.box K) ((R.layouts K).layout ((A.blocks K).rowLabel i)).degSide (rowTestPoly D K (A.blocks K) i) ∧
    ((R.layouts K).layout ((A.blocks K).rowLabel i)).degSide + 2 ≤ ((R.layouts K).layout ((A.blocks K).rowLabel i)).degCoef ∧
    IsPressureSegmentation ((R.layouts K).layout ((A.blocks K).rowLabel i))

private theorem tests_valid_of_polyShape {A : AssemblyEntry D R}
    (inst : Instance.IsRowInstance D τ) (rows : RowConditions D R A)
    (cell : CellCalculusConditions D R)
    (shape : ∀ K i, IsTestOfShape (D.mesh.box K) (rowSideDegree A K i)
      (rowTestPoly D K (A.blocks K) i)) : NativeTestGeometry A := by
  intro K i
  have hres := rows.mesh_valid.tested_sub K (rows.label_tested K i)
  have volume := (cell.layouts_valid K).layout_volumeDeg _ hres
  have side := (cell.layouts_valid K).layout_skeletonDeg _ hres
  have geometry := rows.mesh_valid.volumeDeg_ge K _ hres
  rw [← volume, ← side, max_eq_left (by positivity)] at geometry
  refine ⟨assemblyTest_solenoidal inst rows K i, assemblyTest_axisRegular inst rows K i,
    shape K i, ?_, (cell.pressure_placed K _ hres).1⟩
  exact_mod_cast geometry

theorem tests_valid_of_shape {A : AssemblyEntry D R}
    (inst : Instance.IsRowInstance D τ) (rows : RowConditions D R A)
    (cell : CellCalculusConditions D R) (shape : TestShapeChecks A) : NativeTestGeometry A :=
  tests_valid_of_polyShape inst rows cell fun K i a =>
    physical_shape_of_test _ _ _ _ (shape K i a)

/-- Mask the same coefficients after zero extension to the input layout's common degree. -/
def paddedTestShapeTable {degree : ℕ} (P : CellPoly) (radial vertical : ℕ) (h : P.deg ≤ degree) :
    Tensor (CMat (degree + 1) (degree + 1)) :=
  testShapeTable (AssemblyElimination.ofCoeff (crossPad P h)) radial vertical

def PaddedTestShapeChecks (A : AssemblyEntry D R) (degree : Fin D.mesh.count → ℕ)
    (bound : ∀ K i (a : Fin 3), (rowTestPoly D K (A.blocks K) i a).deg ≤ degree K) : Prop :=
  ∀ K i (a : Fin 3), TreeGauge.EntriesVanish
    (paddedTestShapeTable (rowTestPoly D K (A.blocks K) i a)
      (if a = 2 then rowSideDegree A K i - 1 else rowSideDegree A K i)
      (if a = 0 then rowSideDegree A K i - 1 else rowSideDegree A K i)
      (bound K i a))

theorem tests_valid_of_paddedShape {A : AssemblyEntry D R} {degree : Fin D.mesh.count → ℕ}
    (inst : Instance.IsRowInstance D τ) (rows : RowConditions D R A)
    (cell : CellCalculusConditions D R)
    {bound : ∀ K i (a : Fin 3), (rowTestPoly D K (A.blocks K) i a).deg ≤ degree K}
    (shape : PaddedTestShapeChecks A degree bound) : NativeTestGeometry A := by
  apply tests_valid_of_polyShape inst rows cell
  intro K i a
  let P := rowTestPoly D K (A.blocks K) i a
  obtain ⟨coef, eq⟩ := physical_shape_of_test
    (AssemblyElimination.ofCoeff (crossPad P (bound K i a))) (D.mesh.box K) _ _ (shape K i a)
  exact ⟨coef, fun p => (crossPad_eval _ p P (bound K i a)).symm.trans (eq p)⟩

end
end AlpogeBuckmaster.Translation.AssemblyRows
