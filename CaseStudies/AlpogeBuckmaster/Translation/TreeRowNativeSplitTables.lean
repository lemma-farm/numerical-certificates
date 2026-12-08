import Translation.TreeRowNativeSplitKeys
import Translation.TreeRowNativeSplitFace
import Translation.TreeRowNativeFlux

namespace AlpogeBuckmaster.Translation.TreeRowNative

open NumericalCertificates RealNode EnergyLeaf Breakdown.CertCell Assembly
open Breakdown.CellCert.CellCoordinates (SkeletonKey)
open Breakdown.CellCert.CellFormula Breakdown.CellCert.CellAnalysis
open TreeCandidate.Static TreeCandidate.Program CellReductionCredit TreeRowReason
open private sideTest sideKind from Translation.TreeRowNativeSplitKeys
open private dictionaryTest from Translation.TreeRowNative
open private widthRegion width_of_mem from Translation.TreeRowNativeSplitGeometry
noncomputable section

private def keyInterval (cols : KeyColumns P) : TensorMap [P] [R0,R0,R0,R0] :=
  collect (.cons (constant 0) (.cons (constant 0) (.cons (cols .lower) (.cons (cols .upper) .nil))))

private theorem keyInterval_at (cols : KeyColumns P) (v : Tensor P) (j : Fin 4) :
    scalarAt (boxAt (keyInterval cols) j) v =
      (![0,0,scalarAt (cols .lower) v,scalarAt (cols .upper) v] : Fin 4 → ℝ) j := by
  unfold scalarAt boxAt keyInterval
  rw [TensorMap.pipeMaps_eval]
  simp only [collect_cons_eval, collect_nil_eval]
  fin_cases j <;> rfl

/-- The numerical table for a dictionary test is checked on that key's own physical interval. -/
def dictionaryBasisRegions (cols : KeyColumns P) (basis : Values P (BasisCoefficients q)) :
    List (Region P (Tests width)) :=
  widthRegion (cols .lower) (cols .upper) :: faceBasisRegions (keyInterval cols) basis

def dictionaryCoefficient (basis : Values P (BasisCoefficients q)) (d p : ℕ) : ScalarMap P :=
  if hd : d < q+1 then if hp : p < q+1 then basisCoeff basis ⟨d,hd⟩ ⟨p,hp⟩ else constant 0
  else constant 0

theorem dictionaryCoefficient_of_passes (cols : KeyColumns P) (basis : Values P (BasisCoefficients q))
    (v : Tensor P) (key : SkeletonKey) (matched : cols.Matches v key)
    (canonical : CanonicalKey key) (side : sideKeyGeom key ≠ none)
    (pass : ∀ r ∈ dictionaryBasisRegions (width := width) cols basis, ∀ ε > 0,
      r.Mem v (tests (fun _ => 0) ε)) (d p : ℕ) (hd : d < q+1) (hp : p < q+1) :
    scalarAt (dictionaryCoefficient basis d p) v = dictionaryTest key d p := by
  let lo := scalarAt (cols .lower) v
  let hi := scalarAt (cols .upper) v
  let S : FaceSegment := ⟨false,0,0,lo,hi,CellCalculusLayout.intervalCoef lo hi⟩
  have order : S.lo < S.hi := by
    have h := width_of_mem (cols .lower) (cols .upper) v 1 (pass _ List.mem_cons_self 1 zero_lt_one)
    simpa only [tileWidth_eval, sub_pos] using h
  have gram : CellBasis.Checked (read basis v) 0 S.lo S.hi := by
    have h := faceBasis_of_passes (keyInterval cols) basis v (fun r hr => pass r (List.mem_cons_of_mem _ hr))
    rw [keyInterval_at cols v 2, keyInterval_at cols v 3] at h
    exact h
  have formula := sideTest key canonical (sideKind key side)
  rw [dictionaryCoefficient, dite_eq_left hd, dite_eq_left hp, formula, ← matched .lower, ← matched .upper]
  exact basisCoeff_physical basis v S rfl order gram ⟨d,hd⟩ ⟨p,hp⟩ scalarCoord

end
end AlpogeBuckmaster.Translation.TreeRowNative
