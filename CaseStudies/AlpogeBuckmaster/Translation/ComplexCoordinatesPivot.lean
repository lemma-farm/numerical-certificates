import Auxiliary.ComplexCoordinatesPivot
import Translation.ComplexCoordinates

namespace AlpogeBuckmaster.Translation.ComplexNode
open NumericalCertificates RealNode
open Breakdown.CertCell.Certificate (CoordinateRealification IsCoordinateOn ComplexNodeData SignedTree)
noncomputable section

/-- A positive-slack test of all four pivot residuals on fixed data. -/
def PivotTransportChecks (re im : Tensor (Flags n)) (sgn : Tensor (Vec n))
    (pivot : Tensor (Flags n)) (value radius : Tensor (Vec n))
    (treePivot : Tensor (Flags width)) (slack : Tensor (Vec width)) (factor : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → allPositive [[n],[n],[width],[width]]
    ((pivotTransport n width).eval (pivotArgs re im sgn pivot value radius treePivot slack factor ε))

private theorem allPositive_pivot (o : Tuple Tensor [Vec n, Vec n, Vec width, Vec width]) :
    allPositive [[n],[n],[width],[width]] o ↔
      (∀ j, 0 < o.get .here (vecCoord j)) ∧
      (∀ j, 0 < o.get (.next .here) (vecCoord j)) ∧
      (∀ k, 0 < o.get (.next (.next .here)) (vecCoord k)) ∧
      (∀ k, 0 < o.get (.next (.next (.next .here))) (vecCoord k)) := by
  have vec {m : Nat} (h : Coord [m] → Prop) : (∀ u, h u) ↔ ∀ i, h (vecCoord i) := by
    refine ⟨fun H i => H _, fun H u => ?_⟩
    have eu : vecCoord (u 0) = u := by
      funext a
      exact Fin.cases rfl (fun b => Fin.elim0 b) a
    exact eu ▸ H (u 0)
  cases o with | cons sign o =>
  cases o with | cons distinct o =>
  cases o with | cons image o =>
  cases o with | cons slack o =>
  cases o
  simp only [allPositive, Tuple.get, and_true]
  rw [vec (fun u => 0 < sign u), vec (fun u => 0 < distinct u),
    vec (fun u => 0 < image u), vec (fun u => 0 < slack u)]

open Classical in
/-- Accepted coordinate and pivot tables provide the corresponding three paper conditions. -/
theorem pivotTransport_of_checks (row : N ≃ Fin n) (col : M ≃ Fin width) [Fintype M]
    (re im : Tensor (Flags n)) (sgn : Tensor (Vec n))
    (pivot : Tensor (Flags n)) (value radius : Tensor (Vec n))
    (treePivot : Tensor (Flags width)) (slack : Tensor (Vec width)) (factor : ℝ)
    (localPivot : Finset N) (image : Finset M)
    (hlocal : ∀ j, j ∈ localPivot ↔ pivot (vecCoord (row j)) ≠ 0)
    (himage : ∀ k, k ∈ image ↔ treePivot (vecCoord (col k)) ≠ 0)
    (checks : PivotTransportChecks re im sgn pivot value radius treePivot slack factor) :
    let R := decodeCoordinates row col re im sgn
    IsCoordinateOn R localPivot ∧ image = R.pivotImage localPivot ∧
      ∀ k ∈ image, slack (vecCoord (col k)) ≤ factor * R.slackOn localPivot
        (fun j => value (vecCoord (row j)) - radius (vecCoord (row j))) k := by
  intro R
  have owns (j : N) (k : M) : R.Owns j k ↔
      re (vecCoord (row j)) = ((col k).val : ℤ) ∨ im (vecCoord (row j)) = ((col k).val : ℤ) := by
    simp only [CoordinateRealification.Owns, R, decodeCoordinates, map_decode_apply]
  simp only [PivotTransportChecks, allPositive_pivot, pivotTransport_signEq, pivotTransport_distinct,
    pivotTransport_imageEq, pivotTransport_slackLe] at checks
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro j hj
    let s : ℝ := sgn (vecCoord (row j))
    change s ^ 2 = 1
    have H : (0 : ℝ) ≤ -|s ^ 2 - 1| := by
      apply (nonnegative_iff_positive_slack _).2
      intro ε hε
      have pos := (checks ε hε).1 (row j)
      rw [ite_eq_left ((hlocal j).1 hj), sub_eq_add_neg, add_comm ε] at pos
      exact pos
    have hz : s ^ 2 - 1 = 0 := by
      apply abs_eq_zero.mp
      exact le_antisymm (by linarith) (abs_nonneg _)
    exact sub_eq_zero.mp hz
  · intro j hj k hr hi
    have eRe := (map_decode_apply col _ _).1 hr
    have eIm := (map_decode_apply col _ _).1 hi
    have nRe : re (vecCoord (row j)) ≠ -1 := by
      rw [eRe]
      exact ne_of_gt (lt_of_lt_of_le (by decide : (-1 : ℤ) < 0) (Int.natCast_nonneg _))
    have pos := (checks 1 zero_lt_one).2.1 (row j)
    rw [ite_eq_left ⟨(hlocal j).1 hj, nRe, eRe.trans eIm.symm⟩] at pos
    exact (lt_irrefl _ pos)
  · ext k
    simp only [CoordinateRealification.pivotImage, Finset.mem_filter, Finset.mem_univ, true_and]
    have pos := (checks 1 zero_lt_one).2.2.1 (col k)
    have test : (∃ j : Fin n, pivot (vecCoord j) ≠ 0 ∧
        (re (vecCoord j) = ((col k).val : ℤ) ∨ im (vecCoord j) = ((col k).val : ℤ))) ↔
        treePivot (vecCoord (col k)) ≠ 0 := by
      split at pos
      · assumption
      · exact False.elim (lt_irrefl _ pos)
    rw [himage, ← test]
    constructor
    · rintro ⟨j, hj, h⟩
      exact ⟨row.symm j, (hlocal _).2 (by simpa using hj), (owns _ _).2 (by simpa using h)⟩
    · rintro ⟨j, hj, h⟩
      exact ⟨row j, (hlocal _).1 hj, (owns _ _).1 h⟩
  · intro k hk
    let _ : Fintype N := Fintype.ofEquiv _ row.symm
    have hs : R.slackOn localPivot (fun j => value (vecCoord (row j)) - radius (vecCoord (row j))) k =
        ∑ j : Fin n, if pivot (vecCoord j) ≠ 0 ∧
          (re (vecCoord j) = ((col k).val : ℤ) ∨ im (vecCoord j) = ((col k).val : ℤ))
          then value (vecCoord j) - radius (vecCoord j) else 0 := by
      have filtered : Finset.univ.filter (fun j : N => j ∈ localPivot) = localPivot := by
        ext j
        simp
      rw [CoordinateRealification.slackOn, ← filtered, Finset.sum_filter, ← row.sum_comp]
      apply Finset.sum_congr rfl
      intro j _
      simp only [hlocal, owns]
      by_cases hp : pivot (vecCoord (row j)) ≠ 0 <;> simp [hp]
    rw [hs, ← sub_nonneg]
    apply (nonnegative_iff_positive_slack _).2
    intro ε hε
    have pos := (checks ε hε).2.2.2 (col k)
    rw [ite_eq_left ((himage k).1 hk), add_comm ε] at pos
    exact pos

attribute [local irreducible] PivotTransportChecks

open Classical in
/-- The pointwise table identities attach checked pivot transport to the paper node. -/
theorem complexPivotFields_of_checks {A B : Type} [Fintype A] [Fintype B]
    (T : SignedTree A B) (ν : T.Node) (D : ComplexNodeData A B)
    (row : D.Index ≃ Fin n) (col : A ⊕ B ≃ Fin width)
    (re im : Tensor (Flags n)) (sgn : Tensor (Vec n)) (pivot : Tensor (Flags n))
    (value radius : Tensor (Vec n)) (treePivot : Tensor (Flags width)) (slack : Tensor (Vec width))
    (coords : D.coords = decodeCoordinates row col re im sgn)
    (hlocal : ∀ j, j ∈ D.pivot ↔ pivot (vecCoord (row j)) ≠ 0)
    (himage : ∀ k, k ∈ T.pivots ν ↔ treePivot (vecCoord (col k)) ≠ 0)
    (hvalue : ∀ j, D.pivotValue j = value (vecCoord (row j)))
    (hradius : ∀ j, D.radius j = radius (vecCoord (row j)))
    (hslack : ∀ k, T.slack ν k = slack (vecCoord (col k)))
    (checks : PivotTransportChecks re im sgn pivot value radius treePivot slack D.factor) :
    IsCoordinateOn D.coords D.pivot ∧ T.pivots ν = D.coords.pivotImage D.pivot ∧
      ∀ k ∈ T.pivots ν, T.slack ν k ≤ D.factor * D.coords.slackOn D.pivot
        (fun j => D.pivotValue j - D.radius j) k := by
  rw [coords]
  obtain ⟨coordinate, image, bound⟩ :=
    pivotTransport_of_checks (N := D.Index) (M := A ⊕ B) (n := n) (width := width)
      row col re im sgn pivot value radius treePivot slack D.factor
      D.pivot (T.pivots ν) hlocal himage checks
  refine ⟨coordinate, image, fun k hk => ?_⟩
  simpa only [hvalue, hradius, hslack] using bound k hk

end
end AlpogeBuckmaster.Translation.ComplexNode
