import Translation.TreeRowNativeSplitGeometry
import Translation.TreeRowNativeFace

namespace AlpogeBuckmaster.Translation.TreeRowNative

open NumericalCertificates RealNode EnergyLeaf Breakdown.CertCell Assembly
open Breakdown.CellCert.CellFormula Breakdown.CellCert.CellAnalysis
open TreeCandidate.Program CellReductionCredit TreeRowReason
open private vectorAt vectorAt_eval from Translation.CellReductionCreditCover
noncomputable section

/-- A split tile inherits the original face level and takes its interval from the packed source. -/
def tileFaceView (face : TensorMap [P] [R0,R0,R0,R0]) (a : SplitSources P tiles rows cols terms)
    (i : Fin tiles) : TensorMap [P] [R0,R0,R0,R0] :=
  collect (.cons (boxAt face 0) (.cons (boxAt face 1)
    (.cons (vectorAt a.lower i) (.cons (vectorAt a.upper i) .nil))))

theorem tileFaceView_eval (face : TensorMap [P] [R0,R0,R0,R0]) (a : SplitSources P tiles rows cols terms)
    (i : Fin tiles) (v : Tensor P) :
    (tileFaceView face a i).eval (.cons v .nil) =
      .cons (scalar (scalarAt (boxAt face 0) v))
        (.cons (scalar (scalarAt (boxAt face 1) v))
          (.cons (scalar (read a.lower v (vecCoord i)))
            (.cons (scalar (read a.upper v (vecCoord i))) .nil))) := by
  unfold tileFaceView
  simp only [collect_cons_eval, collect_nil_eval]
  have eq (f : ScalarMap P) : read f v = scalar (scalarAt f v) :=
    congrArg (fun t : Tuple Tensor [R0] => t.get .here) (scalarAt_eval f v)
  rw [eq (boxAt face 0), eq (boxAt face 1), eq (vectorAt a.lower i), eq (vectorAt a.upper i),
    vectorAt_eval, vectorAt_eval]
  rfl

theorem tileFaceView_scalar (face : TensorMap [P] [R0,R0,R0,R0]) (a : SplitSources P tiles rows cols terms)
    (i : Fin tiles) (v : Tensor P) (j : Fin 4) :
    scalarAt (boxAt (tileFaceView face a i) j) v =
      (![scalarAt (boxAt face 0) v, scalarAt (boxAt face 1) v,
        read a.lower v (vecCoord i), read a.upper v (vecCoord i)] : Fin 4 → ℝ) j := by
  unfold boxAt scalarAt
  rw [TensorMap.pipeMaps_eval, tileFaceView_eval]
  fin_cases j <;> rfl

theorem tileBasis_of_passes (face : TensorMap [P] [R0,R0,R0,R0]) (a : SplitSources P tiles rows cols terms)
    (i : Fin tiles) (basis : Values P (BasisCoefficients q)) (v : Tensor P)
    (pass : ∀ r ∈ faceBasisRegions (width := width) (tileFaceView face a i) basis, ∀ ε > 0,
      r.Mem v (tests (fun _ => 0) ε)) :
    CellBasis.Checked (read basis v) 0 (read a.lower v (vecCoord i)) (read a.upper v (vecCoord i)) := by
  have h := faceBasis_of_passes (tileFaceView face a i) basis v pass
  rw [tileFaceView_scalar face a i v 2, tileFaceView_scalar face a i v 3] at h
  exact h

end
end AlpogeBuckmaster.Translation.TreeRowNative
