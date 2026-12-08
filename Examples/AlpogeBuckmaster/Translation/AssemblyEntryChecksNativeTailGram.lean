import Translation.AssemblyEntryChecksNativeSignedGram
import Translation.AssemblyEntryChecksNativePolynomialSelect
import Translation.CellReductionPivotArithmetic
import Translation.AssemblyEntryChecksNativeBlockMaps

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly AssemblyCellBlocks AssemblyRows
open Breakdown.CellCert.CellAnalysis (CellBox)
open CellPolynomials
open CellReductionCredit (scalarAt scalarAt_eval scalarCoord)
open private coefficientCoord from Translation.AssemblyCellBlocks
open private flatPairing flatMoment from Translation.AssemblyRowTail
noncomputable section

abbrev TailCoef (m rows d : ℕ) : TensorTy := ⟨.complex,[m,rows,12,d+1,d+1]⟩
abbrev Walls := [R0,R0,R0,R0]

def tailWalls (K : CellBox) : Tuple Tensor Walls :=
  .cons (fun _ => K.r₁) (.cons (fun _ => K.r₂) (.cons (fun _ => K.z₁) (.cons (fun _ => K.z₂) .nil)))

private def momentTable (d : ℕ) (radial axis : Bool) : TensorMap Walls [Mat (d+1) (d+1)] :=
  tensorMap [lo,hi,bottom,top] =>
    letTensor result : Mat (d+1) (d+1) :=
      if radial then (if axis then radialMoments d lo hi else verticalMoments d lo hi)
      else verticalMoments d bottom top;
    yieldTensors [result]

private theorem momentTable_eval (d : ℕ) (radial axis : Bool) (K : CellBox) :
    ((momentTable d radial axis).eval (tailWalls K)).get .here =
      if radial then
        (if axis then radialMoments d .here (.next .here) else verticalMoments d .here (.next .here)).eval
          (endpoints K.r₁ K.r₂)
      else (verticalMoments d .here (.next .here)).eval (endpoints K.z₁ K.z₂) := by
  cases radial <;> cases axis <;> rfl

private def addScalar : TensorMap [C0,C0] [C0] :=
  tensorMap [a,b] =>
    letTensor out : C0 := ∑ᵀ over [a,b] => a + b;
    yieldTensors [out]

private def addMap (a b : Values P C0) : Values P C0 := (a.pairMaps b).pipeMaps addScalar

private theorem addMap_eval (a b : Values P C0) (w : Tensor P) :
    read (addMap a b) w scalarCoord = read a w scalarCoord + read b w scalarCoord := by
  rw [addMap, read_pairKernel]
  change (∑ u : Coord [], ∑ v : Coord [], (read a w u + read b w v)) = _
  have one (u : Coord []) : u = scalarCoord := by funext i; exact i.elim0
  simp [Coord, one]

private def sumMaps (xs : List (Values P C0)) : Values P C0 :=
  xs.foldr addMap zeroComplex

private theorem sumMaps_eval (xs : List (Values P C0)) (w : Tensor P) :
    read (sumMaps xs) w scalarCoord = (xs.map (fun x => read x w scalarCoord)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change read (addMap x (sumMaps xs)) w scalarCoord = _
    rw [addMap_eval, ih]
    rfl

private def pairKernel : TensorMap [C0,C0,R0,R0] [C0] :=
  tensorMap [a,b,r,z] =>
    letTensor out : C0 := ∑ᵀ over [a,b,r,z] => a * Expr.pair b.re (-b.im) * Expr.toComplex (r*z);
    yieldTensors [out]

private def pairMap (a b : Values P C0) (r z : Values P R0) : Values P C0 :=
  (collect (.cons a (.cons b (.cons r (.cons z .nil))))).pipeMaps pairKernel

private theorem pairMap_eval (a b : Values P C0) (r z : Values P R0) (w : Tensor P) :
    read (pairMap a b r z) w scalarCoord =
      read a w scalarCoord * starRingEnd ℂ (read b w scalarCoord) *
        ((scalarAt r w * scalarAt z w : ℝ) : ℂ) := by
  unfold pairMap TreeCandidate.Program.read
  rw [TensorMap.pipeMaps_eval]
  simp only [collect_cons_eval]
  change (∑ i : Coord [], ∑ j : Coord [], ∑ u : Coord [], ∑ v : Coord [],
    read a w i * starRingEnd ℂ (read b w j) * ((read r w u * read z w v : ℝ) : ℂ)) = _
  have one (u : Coord []) : u = scalarCoord := by funext i; exact i.elim0
  simp [Coord, one]
  rfl

variable {m rows d : ℕ}

private def coefficientView (coef : Values P (TailCoef m rows d)) (mode : Fin m)
    (row : Fin rows) (c : Fin 12) (u v : Fin (d+1)) : Values P C0 :=
  (coef.pipeMaps (polynomialSlice mode c u)).pipeMaps (complexEntry row v)

private theorem coefficientView_eval (coef : Values P (TailCoef m rows d)) (mode : Fin m)
    (row : Fin rows) (c : Fin 12) (u v : Fin (d+1)) (w : Tensor P) :
    read (coefficientView coef mode row c u v) w scalarCoord =
      read coef w (coefficientCoord mode row c u v) := by
  rw [coefficientView, read_pipeMaps, complexEntry_eval, read_pipeMaps, polynomialSlice_read]

private def gramTerm (coef : Values P (TailCoef m rows d)) (mode : Fin m) (wall : TensorMap [P] Walls)
    (axis : Bool) (i j : Fin rows) (c : Fin 12) (u v : Fin (d+1) × Fin (d+1)) : Values P C0 :=
  let r := CellReductionPivot.entry (wall.pipeMaps (momentTable d true axis)) u.1 v.1
  let z := CellReductionPivot.entry (wall.pipeMaps (momentTable d false axis)) u.2 v.2
  pairMap (coefficientView coef mode j c u.1 u.2) (coefficientView coef mode i c v.1 v.2) r z

private def finSum (f : Fin n → Values P C0) : Values P C0 :=
  sumMaps ((List.finRange n).map f)

private theorem finSum_eval (f : Fin n → Values P C0) (w : Tensor P) :
    read (finSum f) w scalarCoord = ∑ i, read (f i) w scalarCoord := by
  rw [finSum, sumMaps_eval, ← List.ofFn_id, List.map_ofFn, List.map_ofFn, List.sum_ofFn]
  rfl

/-- Contract the finite row-tail coefficients with the exact cell moments. -/
def tailGramViewAt (coef : Values P (TailCoef m rows d)) (mode : Fin m)
    (wall : TensorMap [P] Walls) (axis strain : Bool) : Values P (CMat rows rows) :=
  complexGrid fun i j =>
    finSum fun c : Fin 12 =>
      if decide (c.val < 9) = strain then
        finSum fun p => finSum fun s => finSum fun q => finSum fun t =>
          gramTerm coef mode wall axis i j c (p,s) (q,t)
      else zeroComplex

private def poly (coef : Tensor (TailCoef m rows d)) (mode : Fin m) (row : Fin rows) (c : Fin 12) : CellPoly :=
  AssemblyElimination.ofCoeff (fun i j => coef (coefficientCoord mode row c i j))

private theorem gramTerm_eval (coef : Values P (TailCoef m rows d)) (mode : Fin m)
    (wall : TensorMap [P] Walls) (K : CellBox) (axis : Bool)
    (w : Tensor P) (h : wall.eval (.cons w .nil) = tailWalls K)
    (i j : Fin rows) (c : Fin 12) (u v : Fin (d+1) × Fin (d+1)) :
    read (gramTerm coef mode wall axis i j c u v) w scalarCoord =
      (poly (read coef w) mode j c).coef u.1 u.2 *
        starRingEnd ℂ ((poly (read coef w) mode i c).coef v.1 v.2) *
        (((if axis then gramWeight K u v else flatMoment K u v) : ℝ) : ℂ) := by
  simp only [gramTerm, pairMap_eval, coefficientView_eval, CellReductionPivot.entry_eval,
    TensorMap.pipeMaps_eval, h, momentTable_eval, ite_true, Bool.false_eq_true, ite_false]
  cases axis <;> rfl

set_option maxHeartbeats 500000 in
theorem tailGramViewAt_eval (coef : Values P (TailCoef m rows d)) (mode : Fin m)
    (wall : TensorMap [P] Walls) (K : CellBox) (axis strain : Bool)
    (w : Tensor P) (axisMatch : axis = true ↔ K.IsAxis) (wallMatch : wall.eval (.cons w .nil) = tailWalls K)
    (i j : Fin rows) :
    read (tailGramViewAt coef mode wall axis strain) w (pairCoord i j) =
      ∑ c : Fin 12, if decide (c.val < 9) = strain then
        tailPairing K (poly (read coef w) mode j c) (poly (read coef w) mode i c) else 0 := by
  rw [tailGramViewAt, complexGrid_eval]
  change read (finSum _) w scalarCoord = _
  rw [finSum_eval]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs
  · simp_rw [finSum_eval, gramTerm_eval coef mode wall K axis w wallMatch]
    unfold tailPairing
    cases ha : axis with
    | false =>
      have zero : K.r₁ ≠ 0 := fun hz => Bool.false_ne_true (ha.symm.trans (axisMatch.mpr hz))
      simp only [ite_eq_right zero, flatPairing, Fintype.sum_prod_type]
      rfl
    | true =>
      have zero : K.r₁ = 0 := axisMatch.mp ha
      rw [ite_eq_left zero]
      simp only [polynomialPairing, Fintype.sum_prod_type, ite_true]
      rfl
  · rfl

variable {D : CellLayerData k C e m} {R : CellCalculusEntry D}
    (L : Axes D R) (block : Values P (CVec (AssemblyCellBlocks.Packed.width L)))

private def tailCoefficientView (K : Fin D.mesh.count) :
    Values P (TailCoef (Fintype.card (L.cell K).modes) (L.cell K).rows (L.cell K).tailDegree) :=
  block.pipeMaps (AssemblyCellBlocks.Packed.polynomialBlock (blockFieldOffset L K 11))

private def zeroTailGram (rows : ℕ) : Values P (CMat rows rows) :=
  tensorMap [_w] =>
    letTensor g : CMat rows rows := ∑ᵀ (_i,_j) over [] => 0;
    yieldTensors [g]

def tailGramView (K : Fin D.mesh.count) (label : Label) (axis strain : Bool)
    (walls : TensorMap [P] Walls) : Values P (CMat (L.cell K).rows (L.cell K).rows) :=
  if h : label ∈ (L.cell K).modes then
    tailGramViewAt (tailCoefficientView L block K) ((L.cell K).modeIndex ⟨label,h⟩) walls axis strain
  else zeroTailGram _

set_option maxHeartbeats 550000 in
theorem tailGramView_eval (codes : ∀ K, AssemblyCellBlocks.Packed.Codes (L.cell K)) (w : Tensor P)
    (actuator : Fin D.mesh.count → ℕ → ℝ → Breakdown.Space → Breakdown.Space)
    (K : Fin D.mesh.count) (label : D.mesh.resolved K) (axis strain : Bool) (walls : TensorMap [P] Walls)
    (axisMatch : axis = true ↔ (D.mesh.box K).IsAxis)
    (wallMatch : walls.eval (.cons w .nil) = tailWalls (D.mesh.box K))
    (i j : Fin (L.cell K).rows) :
    read (tailGramView L block K label.val axis strain walls) w (pairCoord i j) =
      (tailPolys L (AssemblyCellBlocks.Packed.tables L codes block w) actuator).gram K label strain i j := by
  let B := D.mesh.box K
  let W := AssemblyCellBlocks.Packed.tables L codes block w
  change _ = ∑ c : Fin 12, if decide (c.val < 9) = strain then
    tailPairing B (tailPoly L W K j label.val c) (tailPoly L W K i label.val c) else 0
  by_cases hn : label.val ∈ (L.cell K).modes
  · rw [tailGramView, dite_eq_left hn]
    rw [tailGramViewAt_eval (tailCoefficientView L block K) ((L.cell K).modeIndex ⟨label.val,hn⟩)
      walls B axis strain w axisMatch wallMatch i j]
    have coef :
        read (tailCoefficientView L block K) w = (W K).rowTail := read_pipeMaps _ _ _
    rw [coef]
    simp only [poly, tailPoly, coefficients, CellAxes.lookup_of_mem _ _ _ hn]
  · rw [tailGramView, dite_eq_right hn]
    change (0 : ℂ) = _
    symm
    apply Finset.sum_eq_zero
    intro c hc
    simp only [tailPoly, coefficients_of_not_mem _ _ _ hn, tailPairing, flatPairing,
      polynomialPairing, AssemblyElimination.ofCoeff, Pi.zero_apply, map_zero, mul_zero, zero_mul,
      Finset.sum_const_zero, ite_self]

end
end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
