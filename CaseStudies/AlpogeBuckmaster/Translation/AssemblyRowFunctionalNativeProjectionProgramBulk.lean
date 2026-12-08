import Certificate.AssemblyRowFunctionalNativeProjectionProgramBulk
import Translation.AssemblyRowFunctionalNativeProjectionProgramAffine

namespace AlpogeBuckmaster.Translation.AssemblyRows.ProjectionProgram

open NumericalCertificates AssemblyGamma PlaneJoins MeasureTheory
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open InstanceDataPins (Coefficients)
open ComplexNode (CMat)
open TreeCandidate.Program (read read_pipeMaps read_pairKernel)
open TreeGauge (EntriesVanish)
open private columnSquare from Certificate.AssemblyRowFunctionalNativeProjectionProgramBulk
open private physicalLow_at from Translation.AssemblyRowFunctionalNativeProjectionProgram
noncomputable section

private theorem columnSquare_at (d : ℕ) (x : Tensor (PolyColumns 1 1 d)) (i j : Fin (d+1)) :
    read (columnSquare d) x (pairCoord i j) = x (coeffCoord 0 0 i j) := by
  change (∑ u : Coord [1,1,d+1,d+1], x u * gate (k := .complex) i.val (u 2).val *
    gate (k := .complex) j.val (u 3).val) = _
  rw [sum_coeffs]
  change (∑ r : Fin 1, ∑ c : Fin 1, ∑ a : Fin (d+1), ∑ b : Fin (d+1),
    x (coeffCoord r c a b) * gate (k := .complex) i.val a.val * gate (k := .complex) j.val b.val) = _
  simp only [Fintype.sum_unique]
  simp [gate_complex, ← Fin.ext_iff, mul_ite]

/-- Vanishing of the compiled polynomial residual proves the bulk identity at each point. -/
theorem bulkMap_sound {P : TensorTy} {d e t : ℕ}
    (source : TensorMap [P] [PolyColumns 1 1 d]) (low : TensorMap [P] [PolyColumns 1 1 e])
    (bulk : TensorMap [P] [Coefficients t]) (walls : TensorMap [P] Walls) (w : Tensor P)
    (K : CellBox) (hWalls : walls.eval (.cons w .nil) = wallValues K)
    (pass : EntriesVanish (read (bulkMap source low bulk walls) w)) (p : ℝ × ℝ) :
    (referenceTablePoly t (read bulk w)).eval K p =
      atPoint p (polynomialColumns (read source w) 0 0) - projectionPoly (readLow (read low w)) p := by
  let T := (source.pairMaps low).pipeMaps (tailColumns 1 1 d e false)
  let B := referenceColumnMap bulk walls
  let F := (T.pairMaps B).pipeMaps (tailColumns 1 1 (max (d+1) e) t false)
  have hcoeff (i j : Fin (bulkDegree d e t + 1)) : read F w (coeffCoord 0 0 i j) = 0 := by
    have h := pass.at i j
    change read (F.pipeMaps (columnSquare (bulkDegree d e t))) w (pairCoord i j) = 0 at h
    rwa [read_pipeMaps, columnSquare_at] at h
  have zero : polynomialColumns (read F w) 0 0 = 0 := by
    simp [polynomialColumns, physical, hcoeff]
  have sub₁ : polynomialColumns (read T w) 0 0 =
      polynomialColumns (read source w) 0 0 - polynomialColumns (read low w) 0 0 := by
    dsimp only [T]
    rw [read_pairKernel]
    simpa only [polynomialColumns, Bool.false_eq_true, ite_false, one_mul] using
      tailColumns_physical (read source w) (read low w) false 0 0
  have sub₂ : polynomialColumns (read F w) 0 0 =
      polynomialColumns (read T w) 0 0 - polynomialColumns (read B w) 0 0 := by
    dsimp only [F]
    rw [read_pairKernel]
    simpa only [polynomialColumns, Bool.false_eq_true, ite_false, one_mul] using
      tailColumns_physical (read T w) (read B w) false 0 0
  rw [sub₂, sub₁] at zero
  have he := congrArg (atPoint p) (sub_eq_zero.mp zero)
  simp only [map_sub, B, referenceColumnMap_at bulk walls w K hWalls, physicalLow_at] at he
  simpa only [physicalLow_at] using he.symm

/-- The native pass gives the pointwise value of a bulk tail column using
the paper's projection of the original, potentially exceptional-axis source. -/
theorem projectedBulk_of_pass {P : TensorTy} {d e t : ℕ}
    (source : TensorMap [P] [PolyColumns 1 1 d]) (low : TensorMap [P] [PolyColumns 1 1 e])
    (inverse : TensorMap [P] [CMat (powerCount e) (powerCount e)])
    (bulk : TensorMap [P] [Coefficients t]) (walls : TensorMap [P] Walls) (w : Tensor P)
    (K : CellBox) (valid : IsCellBox K) (axis : Bool) (hAxis : axis = decide (K.r₁ = 0))
    (hWalls : walls.eval (.cons w .nil) = wallValues K)
    (sourcePoly : CellPoly) (original : ℝ × ℝ → ℂ)
    (hSource : ∀ p ∈ K.rect, atPoint p (polynomialColumns (read source w) 0 0) = sourcePoly.eval K p)
    (hOriginal : original =ᵐ[volume.restrict K.rect] sourcePoly.eval K)
    (normal : EntriesVanish (read (normalMap source low walls axis) w))
    (inv : EntriesVanish (read (inverseMap (d := e) inverse walls axis) w))
    (bulkCheck : EntriesVanish (read (bulkMap source low bulk walls) w))
    (p : ℝ × ℝ) (hp : p ∈ K.rect) :
    (referenceTablePoly t (read bulk w)).eval K p =
      sourcePoly.eval K p - K.proj e e original p := by
  have hProj := projectionChecks_of_pass source low inverse walls w K valid axis hAxis hWalls
    sourcePoly hSource normal inv
  rw [bulkMap_sound source low bulk walls w K hWalls bulkCheck, hSource p hp,
    proj_eq_of_checks K valid hOriginal hProj]

end
end AlpogeBuckmaster.Translation.AssemblyRows.ProjectionProgram
