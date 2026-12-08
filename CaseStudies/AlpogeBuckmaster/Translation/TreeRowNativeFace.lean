import Translation.TreeRowNativeArithmetic
import Translation.CellReductionCreditNativeDatum
import Translation.TreeRowNative

namespace AlpogeBuckmaster.Translation.TreeRowNative

open NumericalCertificates RealNode ComplexNode EnergyLeaf Breakdown.CertCell
open Breakdown.CellCert.CellFormula Breakdown.CellCert.CellAnalysis
open TreeCandidate.Program CellReductionCredit
open CellCalculusRecord (FiniteLayout)
open private liftCheck liftCheck_mem reads from Translation.TreeCandidateGaugeProgram
noncomputable section

variable {shift : RowShift.Layout n} {l : FiniteLayout Q shift k}

/-- The physical face view uses the four walls of the same cell as the tree row. -/
def faceOn (cell : Values P Q) (K : Fin n) (tag : Fin 4) :
    TensorMap [P] [R0,R0,R0,R0] :=
  (cell.pipeMaps (l.toLayout.endpoints K)).pipeMaps (faceBounds tag)

def readFace (cell : Values P Q) (v : Tensor P) (K : Fin n) (tag : Fin 4) : FaceSegment :=
  CellCalculusLayout.face ((l.toLayout.mesh (read cell v)).box K) CellCalculusLayout.intervalCoef tag

theorem faceOn_eval (cell : Values P Q) (v : Tensor P) (K : Fin n) (tag : Fin 4) :
    (faceOn (l := l) cell K tag).eval (.cons v .nil) = faceTuple (readFace (l := l) cell v K tag) := by
  rw [faceOn, TensorMap.pipeMaps_eval, TensorMap.pipeMaps_eval, readTuple,
    l.toLayout.endpoints_eq]
  exact faceBounds_eval _ _ _

theorem faceOn_scalar (cell : Values P Q) (v : Tensor P) (K : Fin n) (tag : Fin 4) (j : Fin 4) :
    scalarAt (boxAt (faceOn (l := l) cell K tag) j) v =
      (![ (readFace (l := l) cell v K tag).level, (readFace (l := l) cell v K tag).other,
           (readFace (l := l) cell v K tag).lo, (readFace (l := l) cell v K tag).hi ] : Fin 4 → ℝ) j := by
  have eq := faceOn_eval (l := l) cell v K tag
  unfold boxAt scalarAt
  rw [TensorMap.pipeMaps_eval, eq]
  fin_cases j <;> rfl

/-- Check a finite coefficient table as the unweighted orthonormal basis on the actual segment. -/
def faceBasisRegions (face : TensorMap [P] [R0,R0,R0,R0])
    (basis : Values P (BasisCoefficients q)) : List (Region P (Tests width)) :=
  (CellBasis.checks q 0).map fun r =>
    liftCheck (.cons basis (.cons (boxAt face 2) (.cons (boxAt face 3) .nil))) r.residuals

theorem faceBasis_of_passes (face : TensorMap [P] [R0,R0,R0,R0])
    (basis : Values P (BasisCoefficients q)) (v : Tensor P)
    (pass : ∀ r ∈ faceBasisRegions (width := width) face basis, ∀ ε > 0,
      r.Mem v (tests (fun _ => 0) ε)) :
    CellBasis.Checked (read basis v) 0 (scalarAt (boxAt face 2) v) (scalarAt (boxAt face 3) v) := by
  constructor
  intro r hr ε hε
  let maps : Tuple (Values P) [BasisCoefficients q,R0,R0] :=
    .cons basis (.cons (boxAt face 2) (.cons (boxAt face 3) .nil))
  let checked := liftCheck (width := width) maps r.residuals
  have mem : checked ∈ faceBasisRegions face basis := List.mem_map.mpr ⟨r,hr,rfl⟩
  have h : (liftCheck (width := width) maps r.residuals).Mem v (tests (fun _ => 0) ε) :=
    pass checked mem ε hε
  rw [liftCheck_mem] at h
  have scalarRead (f : ScalarMap P) : read f v = fun _ => scalarAt f v := by
    exact congrArg (fun t : Tuple Tensor [R0] => t.get .here) (scalarAt_eval f v)
  simp only [maps, reads, Tuple.append, scalarRead] at h
  exact h

end
end AlpogeBuckmaster.Translation.TreeRowNative
