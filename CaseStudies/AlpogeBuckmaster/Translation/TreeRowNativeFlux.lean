import Translation.TreeRowNativeFace

namespace AlpogeBuckmaster.Translation.TreeRowNative

open NumericalCertificates RealNode ComplexNode EnergyLeaf Breakdown.CertCell
open Breakdown.CellCert.CellFormula Breakdown.CellCert.CellAnalysis
open TreeCandidate.Program CellReductionCredit TreeRowReason
open ComplexNode.CoordinateEvaluation (sum_gate_vec)
open private read_entry from Auxiliary.CellBasisChecks
open private liftCheck liftCheck_mem reads collect_eval from Translation.TreeCandidateGaugeProgram
noncomputable section

/-- The selected normalized test coefficient from the checked unweighted face table. -/
def basisCoeff (basis : Values P (BasisCoefficients q)) (i j : Fin (q+1)) : Values P R0 :=
  basis.pipeMaps (tensorMap [a] =>
    letTensor x : R0 := ∑ᵀ over [a[k,m] as v] => v*δ[.integer i.val,k]*δ[.integer j.val,m];
    yieldTensors [x])

theorem basisCoeff_at (basis : Values P (BasisCoefficients q)) (v : Tensor P)
    (i j : Fin (q+1)) (o : Coord []) :
    read (basisCoeff basis i j) v o = read basis v (pairCoord i j) := by
  rw [basisCoeff, read_pipeMaps]
  change (∑ u : Coord [q+1,q+1], (read basis v u) *
    (CoordinateEvaluation.gate i (u 0) : ℝ) * (CoordinateEvaluation.gate j (u 1) : ℝ)) = _
  exact read_entry _ i j

theorem basisCoeff_physical (basis : Values P (BasisCoefficients q)) (v : Tensor P)
    (S : FaceSegment) (canonical : S.testCoef = CellCalculusLayout.intervalCoef S.lo S.hi)
    (order : S.lo < S.hi) (checked : CellBasis.Checked (read basis v) 0 S.lo S.hi)
    (i j : Fin (q+1)) (o : Coord []) :
    read (basisCoeff basis i j) v o = S.testCoef i j := by
  have eq := CellBasis.rowPoly_canonical order (fun x _ => by simp) checked i
  rw [canonical,basisCoeff_at]
  change _ = _
  simpa only [CellBasis.rowPoly_coeff, dite_eq_left j.isLt, CellCalculusLayout.intervalCoef, pow_zero] using
    congrArg (fun p : Polynomial ℝ => p.coeff j) eq

private def vectorRow (slaved : ℕ) : TensorMap [CVec slaved] [CMat 1 slaved] :=
  tensorMap [v] =>
    letTensor row : CMat 1 slaved := ∑ᵀ (i,j) over [v[j] as z] => z;
    yieldTensors [row]

private theorem vectorRow_eval (v : Tensor (CVec slaved)) (j : Fin slaved) :
    read (vectorRow slaved) v (pairCoord (0 : Fin 1) j) = v (vecCoord j) := by
  change (∑ x : Coord [slaved], v x * (CoordinateEvaluation.gate j (x 0) : ℂ)) = _
  exact sum_gate_vec v j

private def endpointPart (P : TensorTy) (conj : Bool) (p : Parts slaved) : Values P (CVec slaved) :=
  (partRow P slaved conj p.1 p.2).pipeMaps (singletonRow slaved)

private theorem endpointPart_at (v : Tensor P) (conj : Bool) (p : Parts slaved) (j : Fin slaved) :
    read (endpointPart P conj p) v (vecCoord j) = Breakdown.CertCell.Assembly.partVec p.1 p.2 conj j := by
  rw [endpointPart,singletonRow_at,partRow_at]

def radialFluxRow (face : TensorMap [P] [R0,R0,R0,R0])
    (basis : Values P (BasisCoefficients 1)) (conj : Bool) (ends : Fin 2 → Parts slaved) :
    Values P (CMat 1 slaved) :=
  let lo := endpointPart P conj (ends 0)
  let hi := endpointPart P conj (ends 1)
  let input := collect (.cons lo (.cons hi (.cons (boxAt face 0) (.cons (basisCoeff basis 0 0) .nil))))
  (input.pipeMaps (radialTileFlux slaved)).pipeMaps (vectorRow slaved)

def axialFluxRow (first : Values P (CVec slaved)) (basis : Values P (BasisCoefficients 1))
    (conj : Bool) (ends : Fin 2 → Parts slaved) : Values P (CMat 1 slaved) :=
  let lo := endpointPart P conj (ends 0)
  let hi := endpointPart P conj (ends 1)
  let input := collect (.cons lo (.cons hi (.cons first (.cons (basisCoeff basis 0 0)
    (.cons (basisCoeff basis 1 0) (.cons (basisCoeff basis 1 1) .nil))))))
  (input.pipeMaps (horizontalTileFlux slaved)).pipeMaps (vectorRow slaved)

private theorem scalarRead (f : ScalarMap P) (v : Tensor P) : read f v = scalar (scalarAt f v) := by
  exact congrArg (fun t : Tuple Tensor [R0] => t.get .here) (scalarAt_eval f v)

private theorem readBasis (basis : Values P (BasisCoefficients 1)) (v : Tensor P) (i j : Fin 2) :
    read (basisCoeff basis i j) v = scalar (read basis v (pairCoord i j)) := by
  funext o
  exact basisCoeff_at basis v i j o

private theorem readCollect (maps : Tuple (Values P) ts) (f : TensorMap ts [T]) (v : Tensor P) :
    read ((collect maps).pipeMaps f) v = (f.eval (reads v maps)).get .here := by
  unfold TreeCandidate.Program.read
  rw [TensorMap.pipeMaps_eval, collect_eval]

theorem radialFluxRow_at (face : TensorMap [P] [R0,R0,R0,R0]) (basis : Values P (BasisCoefficients 1))
    (conj : Bool) (ends : Fin 2 → Parts slaved) (v : Tensor P) (j : Fin slaved) :
    read (radialFluxRow face basis conj ends) v (pairCoord (0 : Fin 1) j) =
      ((-(read basis v (pairCoord (0 : Fin 2) (0 : Fin 2)) / scalarAt (boxAt face 0) v) : ℝ) : ℂ) *
      (Assembly.partVec (ends 1).1 (ends 1).2 conj j - Assembly.partVec (ends 0).1 (ends 0).2 conj j) := by
  rw [radialFluxRow, read_pipeMaps, vectorRow_eval, readCollect]
  simp only [reads, scalarRead, radialTileFlux_eval, endpointPart_at]
  rw [show scalarAt (basisCoeff basis 0 0) v = read basis v (pairCoord (0 : Fin 2) (0 : Fin 2)) from
    basisCoeff_at basis v 0 0 scalarCoord]

theorem axialFluxRow_at (first : Values P (CVec slaved)) (basis : Values P (BasisCoefficients 1))
    (conj : Bool) (ends : Fin 2 → Parts slaved) (v : Tensor P) (j : Fin slaved) :
    read (axialFluxRow first basis conj ends) v (pairCoord (0 : Fin 1) j) =
      ((read basis v (pairCoord (0 : Fin 2) (0 : Fin 2)) /
        read basis v (pairCoord (1 : Fin 2) (0 : Fin 2)) : ℝ) : ℂ) *
      (read first v (vecCoord j) - (read basis v (pairCoord (1 : Fin 2) (1 : Fin 2)) : ℂ) *
        (Assembly.partVec (ends 1).1 (ends 1).2 conj j - Assembly.partVec (ends 0).1 (ends 0).2 conj j)) := by
  rw [axialFluxRow, read_pipeMaps, vectorRow_eval, readCollect]
  simp only [reads, readBasis, horizontalTileFlux_eval, endpointPart_at]

/-- The radial division requires a positive radius. The axial division requires nonzero degree-one offset. -/
def fluxDenominatorRegion (radial : Bool) (face : TensorMap [P] [R0,R0,R0,R0])
    (basis : Values P (BasisCoefficients 1)) : Region P (Tests width) :=
  fromKernel (ss := [[]]) (static (if radial then boxAt face 0 else basisCoeff basis 1 0))
    (if radial then .ret (.cons .here .nil) else tileSquare)

theorem fluxDenominator_of_mem (radial : Bool) (face : TensorMap [P] [R0,R0,R0,R0])
    (basis : Values P (BasisCoefficients 1)) (v : Tensor P)
    (pass : (fluxDenominatorRegion (width := width) radial face basis).Mem v (tests (fun _ => 0) 1)) :
    if radial then 0 < scalarAt (boxAt face 0) v
      else read basis v (pairCoord (1 : Fin 2) (0 : Fin 2)) ≠ 0 := by
  cases radial
  · rw [fluxDenominatorRegion, kernel_mem, static_eval, scalarAt_eval] at pass
    have sq : TileNonzeroCheck (scalarAt (basisCoeff basis 1 0) v) := pass.1 scalarCoord
    have eq : scalarAt (basisCoeff basis 1 0) v = read basis v (pairCoord (1 : Fin 2) (0 : Fin 2)) :=
      basisCoeff_at basis v 1 0 scalarCoord
    simpa only [Bool.false_eq_true, ite_false, eq] using sq.ne_zero
  · rw [fluxDenominatorRegion, kernel_mem, static_eval, scalarAt_eval] at pass
    exact pass.1 scalarCoord

end
end AlpogeBuckmaster.Translation.TreeRowNative
