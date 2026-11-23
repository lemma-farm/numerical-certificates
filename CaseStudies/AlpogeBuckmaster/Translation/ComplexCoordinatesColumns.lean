import Auxiliary.ComplexCoordinatesColumns
import Translation.ComplexCoordinates

namespace AlpogeBuckmaster.Translation.ComplexNode
open NumericalCertificates RealNode
open Matrix
open Breakdown.CertCell.Certificate (SignedTree ComplexNodeData)
noncomputable section

variable {neg : Nat}

/-- Use the tree's column data and the DSL's projected real and imaginary copies. -/
def projectedPlacementTables {A B : Type} (T : SignedTree A B) (factor : ℝ)
    (node : T.Node ≃ Fin nodes) (coord : A ⊕ B ≃ Fin width) (col : T.Column ≃ Fin cols)
    (coords : Tensor (CMat n width)) (negative : Tensor (CMat n neg))
    (placeRe placeIm : Tensor (Flags neg)) : ColumnPlacementTables width neg cols :=
  let projected := (realColumns n width neg).eval (realColumnArgs coords negative factor)
  { placeRe := placeRe
    placeIm := placeIm
    owner := fun u => (node (T.columnNode (col.symm (u 0)))).val
    columns := fun u => T.column (col.symm (u 1)) (coord.symm (u 0))
    expectedRe := projected.get .here
    expectedIm := projected.get (.next .here) }

open Classical in
/-- The actual projection and placement checks establish the paper's
negative-column field on the same node and tree. -/
theorem complexColumns_of_checks {A B : Type} (T : SignedTree A B) (ν : T.Node)
    (D : ComplexNodeData A B) (row : D.Index ≃ Fin n) (coord : A ⊕ B ≃ Fin width)
    (negIndex : D.Neg ≃ Fin neg) (node : T.Node ≃ Fin nodes) (col : T.Column ≃ Fin cols)
    (coords : Tensor (CMat n width)) (negative : Tensor (CMat n neg))
    (placeRe placeIm : Tensor (Flags neg))
    (hcoords : ∀ j k, coords (pairCoord (row j) (coord k)) = D.coords.matrix j k)
    (hnegative : ∀ j c, negative (pairCoord (row j) (negIndex c)) = D.negColumns j c)
    (checks : ColumnPlacementChecks (node ν).val
      (projectedPlacementTables T D.factor node coord col coords negative placeRe placeIm)) :
    ∃ e : D.Neg ⊕ D.Neg → T.Column, Function.Injective e ∧ ∀ c,
      T.columnNode (e c) = ν ∧ T.column (e c) =
        (haveI := D.indexFintype
         Breakdown.CertCell.Certificate.realColumns D.coords.matrix D.factor D.negColumns c) := by
  obtain ⟨placement, inj, own, valuesRe, valuesIm⟩ := placement_of_checks _ _ checks
  let both := negIndex.sumCongr negIndex
  let e : D.Neg ⊕ D.Neg → T.Column := col.symm ∘ placement ∘ both
  have projected (k : A ⊕ B) (c : D.Neg) :
      (∑ j : Fin n, star (coords (pairCoord j (coord k))) * negative (pairCoord j (negIndex c))) =
        @Matrix.mulVec (A ⊕ B) D.Index ℂ _ D.indexFintype
          D.coords.matrixᴴ (fun i => D.negColumns i c) k := by
    let _ : Fintype D.Index := D.indexFintype
    rw [← row.sum_comp (fun j => star (coords (pairCoord j (coord k))) * negative (pairCoord j (negIndex c)))]
    simp [hcoords, hnegative, mulVec, dotProduct]
  refine ⟨e, col.symm.injective.comp (inj.comp both.injective), fun c => ⟨?_, ?_⟩⟩
  · have ho := own (both c)
    change ((node (T.columnNode (e c))).val : ℤ) = (node ν).val at ho
    apply node.injective
    apply Fin.ext
    exact_mod_cast ho
  · funext k
    cases c with
    | inl c =>
      have hv := valuesRe (coord k) (negIndex c)
      change T.column (e (.inl c)) (coord.symm (coord k)) =
        ((realColumns n width neg).eval (realColumnArgs coords negative D.factor)).get .here
          (pairCoord (coord k) (negIndex c)) at hv
      rw [coord.symm_apply_apply, realColumns_re, projected] at hv
      simpa only [Breakdown.CertCell.Certificate.realColumns] using hv
    | inr c =>
      have hv := valuesIm (coord k) (negIndex c)
      change T.column (e (.inr c)) (coord.symm (coord k)) =
        ((realColumns n width neg).eval (realColumnArgs coords negative D.factor)).get (.next .here)
          (pairCoord (coord k) (negIndex c)) at hv
      rw [coord.symm_apply_apply, realColumns_im, projected] at hv
      simpa only [Breakdown.CertCell.Certificate.realColumns] using hv

open Classical in
/-- The placement checks may consume the coordinate matrix directly from the optional-index tables. -/
theorem complexColumns_of_decoded_checks {A B : Type} (T : SignedTree A B) (ν : T.Node)
    (D : ComplexNodeData A B) (row : D.Index ≃ Fin n) (coord : A ⊕ B ≃ Fin width)
    (negIndex : D.Neg ≃ Fin neg) (node : T.Node ≃ Fin nodes) (col : T.Column ≃ Fin cols)
    (re im : Tensor (Flags n)) (sgn : Tensor (Vec n)) (negative : Tensor (CMat n neg))
    (placeRe placeIm : Tensor (Flags neg))
    (hcoords : D.coords = decodeCoordinates row coord re im sgn)
    (hnegative : ∀ j c, negative (pairCoord (row j) (negIndex c)) = D.negColumns j c)
    (checks : ColumnPlacementChecks (node ν).val
      (projectedPlacementTables T D.factor node coord col
        (((coordinates n width).eval (.cons re (.cons im (.cons sgn .nil)))).get .here)
        negative placeRe placeIm)) :
    ∃ e : D.Neg ⊕ D.Neg → T.Column, Function.Injective e ∧ ∀ c,
      T.columnNode (e c) = ν ∧ T.column (e c) =
        (haveI := D.indexFintype
         Breakdown.CertCell.Certificate.realColumns D.coords.matrix D.factor D.negColumns c) := by
  refine complexColumns_of_checks T ν D row coord negIndex node col
    (((coordinates n width).eval (.cons re (.cons im (.cons sgn .nil)))).get .here)
    negative placeRe placeIm ?_ hnegative checks
  intro j k
  rw [hcoords, coordinates_matrix row coord re im sgn j k]
  unfold Breakdown.CertCell.Certificate.CoordinateRealification.matrix
  split_ifs <;> rfl

end
end AlpogeBuckmaster.Translation.ComplexNode
