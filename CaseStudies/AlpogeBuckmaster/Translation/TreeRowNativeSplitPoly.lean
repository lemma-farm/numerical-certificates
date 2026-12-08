import Translation.TreeRowNativeFaceTest
import Translation.TreeGaugeStack
import Translation.TreeRowReasonPoly
import Translation.TreeRowNativeSplitGeometry

namespace AlpogeBuckmaster.Translation.TreeRowNative

open NumericalCertificates RealNode EnergyLeaf Breakdown.CertCell Assembly
open Breakdown.CellCert.CellCoordinates (SkeletonKey)
open Breakdown.CellCert.CellFormula Breakdown.CellCert.CellAnalysis
open TreeCandidate.Program CellReductionCredit TreeGaugePhysical TreeRowReason
open ComplexNode.CoordinateEvaluation (sum_gate)
open private testCoord dictionaryTest from Translation.TreeRowNative
open private padded from Translation.TreeRowReasonPoly
noncomputable section

private def selectTest (i : Fin tiles) (j : Fin rows) (l : Fin cols) :
    TensorMap [⟨.real,[tiles,rows,cols]⟩] [R0] :=
  tensorMap [A] =>
    letTensor result : R0 := ∑ᵀ over [A[t,d,m] as x] =>
      x * δ[.integer i.val,t] * δ[.integer j.val,d] * δ[.integer l.val,m];
    yieldTensors [result]

private def testEntry (a : SplitSources P tiles rows cols terms) (i : Fin tiles) (j : Fin rows) (l : Fin cols) :
    ScalarMap P :=
  a.test.pipeMaps (selectTest i j l)

private theorem sumThree (f : Coord [tiles,rows,cols] → ℝ) :
    (∑ u, f u) = ∑ r : Fin tiles, ∑ s : Fin rows, ∑ t : Fin cols, f (Fin.cases r (pairCoord s t)) := by
  let e : Fin tiles × Coord [rows,cols] ≃ Coord [tiles,rows,cols] :=
    { toFun := fun p => Fin.cases p.1 p.2
      invFun := fun u => ⟨u 0,fun t => u t.succ⟩
      left_inv := fun _ => rfl
      right_inv := fun u => by funext t; exact Fin.cases rfl (fun _ => rfl) t }
  rw [← e.sum_comp,Fintype.sum_prod_type]
  simp only [sumMatrix]
  rfl

private theorem tripleEq (r : Fin tiles) (s : Fin rows) (t : Fin cols) :
    (Fin.cases r (pairCoord s t) : Coord [tiles,rows,cols]) = testCoord r s t := by
  funext o
  fin_cases o <;> rfl

private theorem testFirst (r : Fin tiles) (s : Fin rows) (t : Fin cols) : testCoord r s t 0 = r := rfl
private theorem testSecond (r : Fin tiles) (s : Fin rows) (t : Fin cols) : testCoord r s t 1 = s := rfl
private theorem testThird (r : Fin tiles) (s : Fin rows) (t : Fin cols) : testCoord r s t 2 = t := rfl

private theorem selectTest_at (f : Tensor ⟨.real,[tiles,rows,cols]⟩)
    (i : Fin tiles) (j : Fin rows) (l : Fin cols) :
    read (selectTest i j l) f scalarCoord = f (testCoord i j l) := by
  change (∑ u : Coord [tiles,rows,cols], f u *
    (ComplexNode.CoordinateEvaluation.gate i (u 0) : ℝ) *
    (ComplexNode.CoordinateEvaluation.gate j (u 1) : ℝ) *
    (ComplexNode.CoordinateEvaluation.gate l (u 2) : ℝ)) = _
  rw [sumThree]
  simp only [tripleEq, testFirst, testSecond, testThird, sum_gate]

private theorem testEntry_at (a : SplitSources P tiles rows cols terms) (v : Tensor P)
    (i : Fin tiles) (j : Fin rows) (l : Fin cols) :
    scalarAt (testEntry a i j l) v = read a.test v (testCoord i j l) := by
  change read (testEntry a i j l) v scalarCoord = _
  rw [testEntry,read_pipeMaps]
  exact selectTest_at _ _ _ _

private def tileScales (a : SplitSources P tiles rows cols terms) (i : Fin tiles) :
    Values P (Vec terms) :=
  a.coefficient.pipeMaps (tensorMap [A] =>
    letTensor result : Vec terms := ∑ᵀ (k) over [A[t,k] as x] => x * δ[.integer i.val,t];
    yieldTensors [result])

private theorem tileScales_at (a : SplitSources P tiles rows cols terms) (v : Tensor P)
    (i : Fin tiles) (j : Fin terms) :
    read (tileScales a i) v (vecCoord j) = read a.coefficient v (pairCoord i j) := by
  rw [tileScales,read_pipeMaps]
  let f := read a.coefficient v
  change (∑ u : Coord [tiles,terms], f u * (ComplexNode.CoordinateEvaluation.gate i (u 0) : ℝ) *
    (ComplexNode.CoordinateEvaluation.gate j (u 1) : ℝ)) = _
  rw [sumMatrix]
  change (∑ s : Fin tiles, ∑ t : Fin terms, f (pairCoord s t) *
    (ComplexNode.CoordinateEvaluation.gate i s : ℝ) *
    (ComplexNode.CoordinateEvaluation.gate j t : ℝ)) = _
  simp only [sum_gate]
  rfl

def tileTestEntry (t : SplitCode slaved keys) (a : SplitSources P t.tiles t.testRows t.testPowers (t.degree+1))
    (dictionary : Fin keys → ℕ → ℕ → ScalarMap P) (i : Fin t.tiles) (j l : ℕ) : ScalarMap P :=
  match t.test i with
  | .packed => if hj : j < t.testRows then if hl : l < t.testPowers
    then testEntry a i ⟨j,hj⟩ ⟨l,hl⟩ else constant 0 else constant 0
  | .dictionary u => dictionary u j l

theorem tileTestEntry_at {D : CellLayerData k C e m} {R : CellCalculus.CellCalculusEntry D} {T : TreeEntry D R}
    (t : SplitCode s keys) (a : SplitSources P t.tiles t.testRows t.testPowers (t.degree+1))
    (dictionary : Fin keys → ℕ → ℕ → ScalarMap P) (v : Tensor P)
    (actual : Fin keys → SkeletonKey) (part : Fin s → T.Slaved) (label : ℤ × ℤ) (key : SkeletonKey)
    (j : Fin t.tiles) (d p : ℕ)
    (same : ∀ u, t.test j = .dictionary u → scalarAt (dictionary u d p) v = dictionaryTest (actual u) d p) :
    scalarAt (tileTestEntry t a dictionary j d p) v =
      (t.decode actual part label key a v).ttest j d p := by
  simp only [tileTestEntry, SplitCode.decode]
  cases h : t.test j
  · by_cases hd : d < t.testRows <;> by_cases hp : p < t.testPowers <;>
      simp [extend, hd, hp, testEntry_at, constant_eval]
  · exact same _ h

private def splitTargetCoefficients (basis : Values P (BasisCoefficients q)) (degree : Fin (q+1))
    (tdeg : ℕ) : Values P (Vec (max degree.val tdeg+1)) :=
  stackScalars fun j =>
    if h : j.val ≤ degree.val
      then basisCoeff basis degree ⟨j.val,h.trans_lt degree.isLt⟩ else constant 0

private def splitTileCoefficients (t : SplitCode s keys)
    (a : SplitSources P t.tiles t.testRows t.testPowers (t.degree+1))
    (dictionary : Fin keys → ℕ → ℕ → ScalarMap P) (degree : ℕ) (i : Fin t.tiles) :
    Values P (Mat (t.degree+1) (max degree t.degree+1)) :=
  stackRows fun j => stackScalars fun l =>
    if l.val ≤ j.val then tileTestEntry t a dictionary i j.val l.val else constant 0

/-- Test the exact coefficient identity for a tile using the physical face table and packed tile scales. -/
def splitPolynomialRegion (t : SplitCode s keys)
    (a : SplitSources P t.tiles t.testRows t.testPowers (t.degree+1))
    (dictionary : Fin keys → ℕ → ℕ → ScalarMap P) (basis : Values P (BasisCoefficients q))
    (degree : Fin (q+1)) (i : Fin t.tiles) : Region P (Tests width) :=
  polynomialRegion (tileScales a i) (splitTileCoefficients t a dictionary degree i)
    (splitTargetCoefficients basis degree t.degree)

theorem splitPolynomial_of_passes {D : CellLayerData k C e m} {R : CellCalculus.CellCalculusEntry D}
    {T : TreeEntry D R} (t : SplitCode s keys)
    (a : SplitSources P t.tiles t.testRows t.testPowers (t.degree+1))
    (dictionary : Fin keys → ℕ → ℕ → ScalarMap P) (v : Tensor P)
    (actual : Fin keys → SkeletonKey) (part : Fin s → T.Slaved) (label : ℤ × ℤ) (key : SkeletonKey)
    (same : ∀ i u d p, t.test i = .dictionary u → d < t.degree+1 → p ≤ d →
      scalarAt (dictionary u d p) v = dictionaryTest (actual u) d p)
    (basis : Values P (BasisCoefficients q)) (degree : Fin (q+1)) (S : FaceSegment)
    (canonical : S.testCoef = CellCalculusLayout.intervalCoef S.lo S.hi) (order : S.lo < S.hi)
    (checked : CellBasis.Checked (read basis v) 0 S.lo S.hi)
    (pass : ∀ i ε, 0 < ε →
      (splitPolynomialRegion (width := width) t a dictionary basis degree i).Mem v (tests (fun _ => 0) ε)) :
    SplitPolyChecks S.radial S.level S.lo S.hi S.testCoef degree (t.decode actual part label key a v) := by
  intro i
  change Fin t.tiles at i
  let w := t.decode actual part label key a v
  have scale : read (tileScales a i) v = (fun o : Coord [t.degree+1] => w.coef i (o 0).val) := by
    funext o
    change Coord [t.degree+1] at o
    let j : Fin (t.degree+1) := o 0
    have eq : vecCoord j = o := by funext l; fin_cases l; rfl
    change read (tileScales a i) v o = w.coef i j
    rw [← eq,tileScales_at]
    exact (extend_at (fun k => read a.coefficient v (pairCoord i k)) j).symm
  have readRow (j : Fin (t.degree+1)) (l : Fin (max degree.val t.degree+1)) :
      read (splitTileCoefficients t a dictionary degree i) v (pairCoord j l) =
        padded (j.val+1) (w.ttest i j.val) l.val := by
    rw [splitTileCoefficients,stackRows_read,stackScalars_read]
    by_cases ok : l.val ≤ j.val
    · rw [ite_eq_left ok]
      change scalarAt (tileTestEntry t a dictionary i j l) v = _
      simpa only [padded,Nat.lt_succ_iff,ite_eq_left ok] using
        tileTestEntry_at t a dictionary v actual part label key i j l (fun u h => same i u j l h j.isLt ok)
    · rw [ite_eq_right ok]
      change scalarAt (constant 0) v = _
      simpa only [padded,Nat.lt_succ_iff,ite_eq_right ok,Int.cast_zero] using (constant_eval (P := P) v 0)
  have rows : read (splitTileCoefficients t a dictionary degree i) v =
      (fun o : Coord [t.degree+1,max degree.val t.degree+1] =>
        padded ((o 0).val+1) (w.ttest i (o 0).val) (o 1).val) := by
    funext o
    change Coord [t.degree+1,max degree.val t.degree+1] at o
    have eq : pairCoord (o 0) (o 1) = o := by funext j; fin_cases j <;> rfl
    exact eq ▸ readRow (o 0) (o 1)
  have readTarget (j : Fin (max degree.val t.degree+1)) :
      read (splitTargetCoefficients basis degree t.degree) v (vecCoord j) =
        padded (degree.val+1) (S.testCoef degree) j.val := by
    rw [splitTargetCoefficients,stackScalars_read]
    by_cases ok : j.val ≤ degree.val
    · simp only [dite_eq_left ok, padded, Nat.lt_succ_iff, ite_eq_left ok]
      exact basisCoeff_physical basis v S canonical order checked degree ⟨j.val,ok.trans_lt degree.isLt⟩ scalarCoord
    · simp only [dite_eq_right ok, padded, Nat.lt_succ_iff, ite_eq_right ok]
      exact (constant_eval v 0).trans Int.cast_zero
  have target : read (splitTargetCoefficients basis degree t.degree) v =
      (fun o : Coord [max degree.val t.degree+1] => padded (degree.val+1) (S.testCoef degree) (o 0).val) := by
    funext o
    change Coord [max degree.val t.degree+1] at o
    have eq : vecCoord (o 0) = o := by funext j; fin_cases j; rfl
    exact eq ▸ readTarget (o 0)
  have h := polynomialRegion_sound (tileScales a i) (splitTileCoefficients t a dictionary degree i)
    (splitTargetCoefficients basis degree t.degree) v (pass i)
  rw [scale,rows,target] at h
  exact h

end
end AlpogeBuckmaster.Translation.TreeRowNative
