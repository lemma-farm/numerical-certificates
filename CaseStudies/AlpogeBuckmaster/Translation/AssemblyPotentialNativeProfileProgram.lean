import Translation.AssemblyPotentialNativeProfileCertificates
import Translation.AssemblyGammaNativePinAffine
import Translation.AssemblyGammaNativePin
import Translation.AssemblyRowFunctionalNativeBand

namespace AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram
open NumericalCertificates RealNode ComplexNode
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open AssemblyGamma hiding conjugate
open AssemblyRows
open AssemblyRows.NativeBand (CoefficientTable conjugateConvolution convolution_eval tableCoeff)
open AssemblyElimination (Coeff)
open TreeCandidate.Program (read readTuple read_pipeMaps read_pairKernel)
open private product collect conjugate from Translation.AssemblyRowCrossCoefficients
open private ref from Translation.AssemblyGammaPolynomials
noncomputable section

abbrev Column (P : TensorTy) (d : ℕ) := TensorMap [P] [CoefficientTable d]

def columnPoly (f : Column P d) (w : Tensor P) : Poly :=
  physical (tableCoeff (read f w))

def referenceColumn (f : Column P d) (walls : TensorMap [P] Walls) : Column P d :=
  (f.pairMaps walls).pipeMaps (referenceToPhysical d)

theorem referenceColumn_poly (f : Column P d) (walls : TensorMap [P] Walls)
    (w : Tensor P) (box : CellBox)
    (wall : walls.eval (.cons w .nil) =
      .cons (fun _ => box.r₁) (.cons (fun _ => box.r₂)
        (.cons (fun _ => box.z₁) (.cons (fun _ => box.z₂) .nil)))) :
    columnPoly (referenceColumn f walls) w = reference box (tableCoeff (read f w)) := by
  have readMap : read (referenceColumn f walls) w = referencePhysicalCoefficients box (read f w) := by
    unfold referenceColumn TreeCandidate.Program.read
    rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, readTuple, wall]
    exact congrArg (fun t => t.get .here) (referenceToPhysical_eval box (read f w))
  rw [columnPoly, readMap]
  exact referencePhysicalCoefficients_poly box (read f w)

private theorem sum_rect_comm {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    (f : I → J → A → Poly) :
    (∑ i, ∑ j, ∑ a, f i j a) = ∑ a, ∑ i, ∑ j, f i j a := by
  calc
    _ = ∑ ij : I × J, ∑ a, f ij.1 ij.2 a := by simp only [Fintype.sum_prod_type]
    _ = ∑ a, ∑ ij : I × J, f ij.1 ij.2 a := Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type]

def padColumn (f : Column P d) (out : ℕ) : Column P out :=
  f.pipeMaps (InstanceDataPins.pad d out)

theorem padColumn_poly (f : Column P d) (w : Tensor P) (h : d ≤ out) :
    columnPoly (padColumn f out) w = columnPoly f w := by
  unfold columnPoly padColumn
  rw [read_pipeMaps]
  exact physical_pad (read f w) h

def sumColumns {I : Type} [Fintype I] (f : I → Column P d) : Column P d :=
  NativeTensor.sum (List.ofFn fun a : Fin (Fintype.card I) => f ((Fintype.equivFin I).symm a))

theorem sumColumns_poly {I : Type} [Fintype I] (f : I → Column P d) (w : Tensor P) :
    columnPoly (sumColumns f) w = ∑ a, columnPoly (f a) w := by
  have e (i j : Fin (d+1)) : tableCoeff (read (sumColumns f) w) i j =
      ∑ a, tableCoeff (read (f a) w) i j := by
    unfold sumColumns tableCoeff
    rw [NativeTensor.sum_eval, List.map_ofFn, List.sum_ofFn]
    exact (Fintype.equivFin I).symm.sum_comp (fun a => read (f a) w (pairCoord i j))
  unfold columnPoly physical
  simp only [e, map_sum, Finset.sum_mul]
  exact sum_rect_comm fun i j a => MvPolynomial.C (tableCoeff (read (f a) w) i j) * monomial i.val j.val

def scaleColumn (s : RowComplexMap P) (f : Column P d) : Column P d :=
  NativeTensor.tabulate fun o => rowMulMap s (NativeTensor.entry f o)

theorem scaleColumn_poly (s : RowComplexMap P) (f : Column P d) (w : Tensor P) :
    columnPoly (scaleColumn s f) w = MvPolynomial.C (rowComplexAt s w) * columnPoly f w := by
  simp [columnPoly, physical, tableCoeff, scaleColumn, rowBinaryMap_eval, Finset.mul_sum, mul_assoc]

def addColumns (a b : Column P d) : Column P d :=
  (a.pairMaps b).pipeMaps (NativeTensor.combine false)

theorem addColumns_poly (a b : Column P d) (w : Tensor P) :
    columnPoly (addColumns a b) w = columnPoly a w + columnPoly b w := by
  simp [columnPoly, physical, tableCoeff, addColumns, read_pairKernel, add_mul, Finset.sum_add_distrib]

theorem zeroColumn_poly (w : Tensor P) :
    columnPoly (NativeTensor.zero : Column P d) w = 0 := by
  simp [columnPoly, physical, tableCoeff]

private theorem physical_collect {I : Type} [Fintype I] (d : ℕ) (f : I → ℂ)
    (place : I → Fin (d+1) × Fin (d+1)) :
    physical (collect d f place) = ∑ a, MvPolynomial.C (f a) *
      monomial (place a).1.val (place a).2.val := by
  classical
  unfold physical collect
  simp only [map_sum, Finset.sum_mul, apply_ite MvPolynomial.C, map_zero, ite_mul, zero_mul]
  rw [sum_rect_comm]
  apply Finset.sum_congr rfl
  intro a _
  let term (ij : Fin (d + 1) × Fin (d + 1)) := MvPolynomial.C (f a) * monomial ij.1.val ij.2.val
  calc
    _ = ∑ ij : Fin (d + 1) × Fin (d + 1), if ij = place a then term ij else 0 := by
      simp only [Fintype.sum_prod_type, term]
    _ = _ := by simp [term, Finset.sum_ite_eq']

set_option maxHeartbeats 900000 in
theorem reference_crossPad (box : CellBox) (f : CellPoly) (bound : f.deg ≤ d) :
    reference (d := d) box (crossPad f bound) = reference (d := f.deg) box f.coef := by
  let subst : Poly →+* Poly := MvPolynomial.eval₂Hom MvPolynomial.C ![
      ref 0 box.r₁ box.r₂, ref 1 box.z₁ box.z₂]
  have e {n : ℕ} (c : Coeff n) : subst (physical (d := n) c) = reference (d := n) box c := by
    simp [subst, physical, reference, monomial, mul_assoc]
  rw [← e (crossPad f bound), ← e f.coef, crossPad, physical_collect, Fintype.sum_prod_type] <;> rfl

private theorem physical_product (a : Coeff d) (b : Coeff e) :
    physical (product a b) = physical a * physical b := by
  rw [product, physical_collect]
  simp only [physical, Fintype.sum_prod_type, map_mul]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl fun i _ => ?_
  apply Finset.sum_congr rfl fun j _ => ?_
  apply Finset.sum_congr rfl fun k _ => ?_
  apply Finset.sum_congr rfl fun t _ => ?_
  simp only [monomial, pow_add]
  ring

private def conjugateColumn (f : Column P d) : Column P d :=
  NativeTensor.tabulate fun o => rowConjugateMap (NativeTensor.entry f o)

/-- Compute the ordinary product by cancelling the first conjugation in the
existing native convolution, preserving its exact output degree. -/
def mulColumns (f : Column P d) (g : Column P e) : Column P (d+e) :=
  ((conjugateColumn f).pairMaps g).pipeMaps (conjugateConvolution d e)

theorem mulColumns_poly (f : Column P d) (g : Column P e) (w : Tensor P) :
    columnPoly (mulColumns f g) w = columnPoly f w * columnPoly g w := by
  unfold columnPoly mulColumns
  rw [read_pairKernel]
  have h : tableCoeff (((conjugateConvolution d e).eval
      (.cons (read (conjugateColumn f) w) (.cons (read g w) .nil))).get .here) =
      product (tableCoeff (read f w)) (tableCoeff (read g w)) := by
    funext i j
    rw [show tableCoeff _ i j = _ from convolution_eval _ _ i j]
    have hc : conjugate (tableCoeff (read (conjugateColumn f) w)) = tableCoeff (read f w) := by
      funext a b
      simp [conjugate, tableCoeff, conjugateColumn]
    rw [hc]
  rw [h, physical_product]

end
end AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram
