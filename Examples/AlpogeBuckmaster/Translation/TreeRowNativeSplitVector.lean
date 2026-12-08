import Translation.TreeRowNativeSplitPoly
import Translation.AssemblyEliminationMatrixProgram

namespace AlpogeBuckmaster.Translation.TreeRowNative

open NumericalCertificates RealNode ComplexNode Breakdown.CertCell Assembly
open Breakdown.CellCert.CellCoordinates (SkeletonKey)
open CellReductionCredit TreeCandidate.Program TreeRowReason
open AssemblyElimination (matrixEntries matrixEntries_at)
open CellPolynomials (C0)
open ComplexNode.CoordinateEvaluation (sum_gate_vec)
open private dictionaryTest from Translation.TreeRowNative
open private tileScales tileScales_at from Translation.TreeRowNativeSplitPoly
open private vectorRow vectorRow_eval endpointPart endpointPart_at readCollect scalarRead
  from Translation.TreeRowNativeFlux
open private reads from Translation.TreeCandidateGaugeProgram
noncomputable section

private def vectorEntry (m : Values P (CVec vars)) (j : Fin vars) : Values P C0 :=
  m.pipeMaps (tensorMap [x] =>
    letTensor v : C0 := ∑ᵀ over [x[k] as z] => z * Expr.toComplex (δ[.integer j.val,k]);
    yieldTensors [v])

private theorem vectorEntry_at (m : Values P (CVec vars)) (j : Fin vars) (v : Tensor P)
    (o : Coord []) : read (vectorEntry m j) v o = read m v (vecCoord j) := by
  rw [vectorEntry,read_pipeMaps]
  change (∑ x : Coord [vars], read m v x * (ComplexNode.CoordinateEvaluation.gate j (x 0) : ℂ)) = _
  exact sum_gate_vec (read m v) j

private def splitParts (t : SplitCode vars keys) (i : Fin t.tiles) (d : ℕ) : Parts vars :=
  if h : d < t.degree+1 then t.parts i ⟨d,h⟩ else (none,none)

private def splitFluxVector (t : SplitCode vars keys)
    (a : SplitSources P t.tiles t.testRows t.testPowers (t.degree+1))
    (dictionary : Fin keys → ℕ → ℕ → ScalarMap P)
    (radial : Bool) (level : ScalarMap P) (conj : Bool) (i : Fin t.tiles) :
    Values P (CVec vars) :=
  let lo := endpointPart P conj (t.ends i 0)
  let hi := endpointPart P conj (t.ends i 1)
  let test := tileTestEntry t a dictionary i
  if radial then
    (collect (.cons lo (.cons hi (.cons level (.cons (test 0 0) .nil))))).pipeMaps
      (radialTileFlux vars)
  else
    let first := endpointPart P conj (splitParts t i 1)
    (collect (.cons lo (.cons hi (.cons first
      (.cons (test 0 0) (.cons (test 1 0) (.cons (test 1 1) .nil))))))).pipeMaps
      (horizontalTileFlux vars)

private def splitTileVector (t : SplitCode vars keys)
    (a : SplitSources P t.tiles t.testRows t.testPowers (t.degree+1))
    (dictionary : Fin keys → ℕ → ℕ → ScalarMap P)
    (radial : Bool) (level : ScalarMap P) (conj : Bool) (i : Fin t.tiles) :
    Values P (CVec vars) :=
  let ordinary := matrixEntries (fun d j => vectorEntry (endpointPart P conj (t.parts i d)) j)
  let special := if t.flux i then splitFluxVector t a dictionary radial level conj i
    else endpointPart P conj (none,none)
  (collect (.cons (tileScales a i) (.cons ordinary (.cons special .nil)))).pipeMaps
    (tileTerms (t.degree+1) vars (t.flux i))

/-- The split target reads its test coefficients and scale table from the packed payload. -/
def splitVector (t : SplitCode vars keys)
    (a : SplitSources P t.tiles t.testRows t.testPowers (t.degree+1))
    (dictionary : Fin keys → ℕ → ℕ → ScalarMap P)
    (radial : Bool) (level : ScalarMap P) (conj : Bool) (sign : ScalarMap P) :
    Values P (CMat 1 vars) :=
  let rows := matrixEntries (fun i j => vectorEntry (splitTileVector t a dictionary radial level conj i) j)
  ((collect (.cons rows (.cons sign .nil))).pipeMaps (sumTiles t.tiles vars)).pipeMaps (vectorRow vars)

private theorem mappedPartVec {D : CellLayerData k C e m} {R : CellCalculus.CellCalculusEntry D} {T : TreeEntry D R}
    (part : Fin vars ≃ T.Slaved) (conj : Bool) (a : Parts vars) (j : Fin vars) :
    partVec a.1 a.2 conj j = partVec (a.1.map part) (a.2.map part) conj (part j) := by
  obtain ⟨re,im⟩ := a
  cases re <;> cases im <;> simp [partVec, part.apply_eq_iff_eq]

set_option maxHeartbeats 600000 in
set_option maxRecDepth 1400 in
theorem splitVector_at {D : CellLayerData k C e m} {R : CellCalculus.CellCalculusEntry D} {T : TreeEntry D R}
    (t : SplitCode vars keys) (a : SplitSources P t.tiles t.testRows t.testPowers (t.degree+1))
    (dictionary : Fin keys → ℕ → ℕ → ScalarMap P)
    (actual : Fin keys → SkeletonKey) (part : Fin vars ≃ T.Slaved) (label : ℤ × ℤ) (key : SkeletonKey)
    (radial : Bool) (level : ScalarMap P) (conj : Bool) (sign : ScalarMap P) (v : Tensor P)
    (hConj : (t.eval.decode label key).conj = conj)
    (hSign : (t.eval.decode label key).sign = scalarAt sign v)
    (dict : ∀ i u d p, t.flux i = true → t.test i = .dictionary u → d ≤ 1 → p ≤ 1 →
      scalarAt (dictionary u d p) v = dictionaryTest (actual u) d p)
    (j : Fin vars) :
    read (splitVector t a dictionary radial level conj sign) v (pairCoord (0 : Fin 1) j) =
      splitTarget part.symm radial (scalarAt level v) (t.decode actual part label key a v) (part j) := by
  let w := t.decode actual part label key a v
  have re (i : Fin t.tiles) (d : ℕ) : w.re i d =
      if h : d < t.degree+1 then (t.parts i ⟨d,h⟩).1.map part else none := rfl
  have im (i : Fin t.tiles) (d : ℕ) : w.im i d =
      if h : d < t.degree+1 then (t.parts i ⟨d,h⟩).2.map part else none := rfl
  have conjEq : w.evaluation.conj = conj := hConj
  have partAt (i : Fin t.tiles) (d : ℕ) :
      partVec (splitParts t i d).1 (splitParts t i d).2 conj j =
        partVec (w.re i d) (w.im i d) w.evaluation.conj (part j) := by
    rw [mappedPartVec part]
    by_cases h : d < t.degree+1 <;> simp [re, im, conjEq, splitParts, h]
  have ends (i : Fin t.tiles) (e : Fin 2) :
      read (endpointPart P conj (t.ends i e)) v (vecCoord j) =
        partVec (w.fre i e) (w.fim i e) w.evaluation.conj (part j) := by
    rw [endpointPart_at, mappedPartVec part]
    change _ = partVec ((t.ends i e).1.map part) ((t.ends i e).2.map part)
      (t.eval.decode label key).conj (part j)
    rw [hConj]
  have test (i : Fin t.tiles) (h : t.flux i = true) (d p : ℕ) (hd : d ≤ 1) (hp : p ≤ 1) :
      scalarAt (tileTestEntry t a dictionary i d p) v = w.ttest i d p :=
    tileTestEntry_at t a dictionary v actual part label key i d p (fun u hu => dict i u d p h hu hd hp)
  have flux (i : Fin t.tiles) (h : t.flux i = true) :
      read (splitFluxVector t a dictionary radial level conj i) v (vecCoord j) =
        RowEntry.tileFlux radial (scalarAt level v) w i (part j) := by
    cases radial <;>
      simp only [splitFluxVector, Bool.false_eq_true, ite_false, ite_true, readCollect, reads, scalarRead,
        horizontalTileFlux_eval, radialTileFlux_eval, ends, test i h 0 0 (by decide) (by decide),
        test i h 1 0 (by decide) (by decide), test i h 1 1 (by decide) (by decide),
        endpointPart_at, partAt, RowEntry.tileFlux, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have tile (i : Fin t.tiles) :
      read (splitTileVector t a dictionary radial level conj i) v (vecCoord j) =
        ∑ d : Fin (t.degree+1), (w.coef i d.val : ℂ) *
          RowEntry.tileVec radial (scalarAt level v) w i d.val (part j) := by
    rw [splitTileVector, readCollect]
    simp only [reads,tileTerms_eval, matrixEntries_at, vectorEntry_at, tileScales_at]
    apply Finset.sum_congr rfl
    intro d _
    have coeff : w.coef i d.val = read a.coefficient v (pairCoord i d) :=
      extend_at (fun e => read a.coefficient v (pairCoord i e)) d
    rw [coeff]
    congr 1
    by_cases h : t.flux i = true ∧ d.val = 0
    · have hw : w.flux i = true ∧ d.val = 0 := h
      simp only [ite_eq_left h, ite_eq_left h.1, flux i h.1, RowEntry.tileVec, ite_eq_left hw]
    · rw [ite_eq_right h]
      have ordinary := partAt i d.val
      simp only [splitParts, dite_eq_left d.isLt] at ordinary
      have hw : ¬ (w.flux i = true ∧ d.val = 0) := h
      simpa only [endpointPart_at, RowEntry.tileVec, ite_eq_right hw] using ordinary
  have signEq : scalarAt sign v = w.evaluation.sign := hSign.symm
  rw [splitVector, read_pipeMaps, vectorRow_eval, readCollect]
  simp only [reads, scalarRead, sumTiles_eval, matrixEntries_at, vectorEntry_at, tile, signEq,
    splitTarget_eq, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_eq_sum_range
    (fun d => (w.coef i d : ℂ) * RowEntry.tileVec radial (scalarAt level v) w i d (part j))] <;> rfl

end
end AlpogeBuckmaster.Translation.TreeRowNative
