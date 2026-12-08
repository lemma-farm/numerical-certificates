import Certificate.AssemblyRowFunctionalNativeProjectionProgramAffine
import Translation.AssemblyGammaNativePinAffine
import Translation.AssemblyRowFunctionalNativeProjectionProgram

namespace AlpogeBuckmaster.Translation.AssemblyRows.ProjectionProgram

open NumericalCertificates AssemblyGamma PlaneJoins
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open InstanceDataPins (Coefficients)
open TreeCandidate.Program (read readTuple read_pipeMaps read_pairKernel)
open private zeroColumn from Certificate.AssemblyRowFunctionalNativeProjectionProgramAffine

noncomputable section

theorem singletonColumn_at (d : ℕ) (c : Tensor (Coefficients d)) (i j : Fin (d+1)) :
    read (singletonColumn d) c (coeffCoord 0 0 i j) = c (pairCoord i j) := by
  change (∑ u : Coord [d+1,d+1], c u * gate (k := .complex) i.val (u 0).val *
    gate (k := .complex) j.val (u 1).val) = _
  rw [sumMatrix]
  change (∑ a : Fin (d+1), ∑ b : Fin (d+1), c (pairCoord a b) * gate (k := .complex) i.val a.val *
    gate (k := .complex) j.val b.val) = _
  simp [gate_complex, ← Fin.ext_iff, mul_ite]

def referenceTablePoly (d : ℕ) (c : Tensor (Coefficients d)) : CellPoly :=
  ⟨d, fun i j => c (pairCoord i j)⟩

/-- The affine expansion uses the raw reference coefficients and exact walls of its parent. -/
theorem referenceColumnMap_at {P : TensorTy} {d : ℕ}
    (coef : TensorMap [P] [Coefficients d]) (walls : TensorMap [P] Walls) (w : Tensor P)
    (K : CellBox) (hWalls : walls.eval (.cons w .nil) = wallValues K) (p : ℝ × ℝ) :
    atPoint p (polynomialColumns (read (referenceColumnMap coef walls) w) 0 0) =
      (referenceTablePoly d (read coef w)).eval K p := by
  have transformed :
      read ((coef.pairMaps walls).pipeMaps (referenceToPhysical d)) w =
        referencePhysicalCoefficients K (read coef w) := by
    unfold TreeCandidate.Program.read
    rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, readTuple, hWalls]
    exact congrArg (fun out => out.get .here) (referenceToPhysical_eval K (read coef w))
  simp only [referenceColumnMap, read_pipeMaps, transformed, polynomialColumns, singletonColumn_at]
  rw [referencePhysicalCoefficients_poly, reference_at]
  rfl

private theorem zeroColumn_sound (w : Tensor P) :
    polynomialColumns (read (zeroColumn P) w) 0 0 = 0 := by
  have z (o : Coord [1,1,1,1]) : read (zeroColumn P) w o = 0 := by
    change (((0 : ℤ) : ℝ) : ℂ) = 0
    norm_num
  simp [polynomialColumns, physical, z]

/-- Affine expansion followed by the paper's bulk radial multiplier. -/
theorem weightedSourceMap_at {P : TensorTy} {d : ℕ}
    (coef : TensorMap [P] [Coefficients d]) (walls : TensorMap [P] Walls) (w : Tensor P)
    (K : CellBox) (hWalls : walls.eval (.cons w .nil) = wallValues K) (axis : Bool) (p : ℝ × ℝ) :
    atPoint p (polynomialColumns (read (weightedSourceMap coef walls axis) w) 0 0) =
      (if axis then 1 else (p.1 : ℂ)) * (referenceTablePoly d (read coef w)).eval K p := by
  let F := read (referenceColumnMap coef walls) w
  let Z := read (zeroColumn P) w
  have expand :
      polynomialColumns (read (weightedSourceMap coef walls axis) w) 0 0 =
        (if !axis then MvPolynomial.X 0 else 1) *
          polynomialColumns F 0 0 - polynomialColumns Z 0 0 := by
    unfold weightedSourceMap
    rw [read_pairKernel]
    exact tailColumns_physical F Z (!axis) 0 0
  rw [expand, map_sub, map_mul, show polynomialColumns Z 0 0 = 0 from zeroColumn_sound w,
    map_zero, sub_zero, referenceColumnMap_at coef walls w K hWalls]
  cases axis <;> simp [atPoint]

end
end AlpogeBuckmaster.Translation.AssemblyRows.ProjectionProgram
