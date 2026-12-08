import Auxiliary.ComplexEnclosureRows
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.ComplexNode
open NumericalCertificates Matrix Breakdown.CertCell.Certificate
noncomputable section
variable {n pos neg : Nat}
attribute [local irreducible] RowsTables.eval

/-- The certificate entry uses the paper's pivot diagonal and conjugate Gram matrices. -/
theorem remainder_eq {I P N : Type*} [Fintype I] [DecidableEq I] [Fintype P] [Fintype N]
    (d : RowsTables n pos neg) (index : I ≃ Fin n) (posIndex : P ≃ Fin pos) (negIndex : N ≃ Fin neg)
    (M S : Matrix I I ℂ) (pivots : Finset I) (value : I → ℝ)
    (plus : Matrix I P ℂ) (minus : Matrix I N ℂ)
    (input : ∀ i j, d.input (pairCoord (index i) (index j)) = M i j)
    (base : ∀ i j, d.base (pairCoord (index i) (index j)) = S i j)
    (pivot : ∀ i, i ∈ pivots ↔ d.pivot (index i))
    (pivotValue : ∀ i, d.pivotValue (vecCoord (index i)) = value i)
    (plusCols : ∀ i c, d.plusCols (pairCoord (index i) (posIndex c)) = plus i c)
    (minusCols : ∀ i c, d.minusCols (pairCoord (index i) (negIndex c)) = minus i c)
    (i j : I) :
    complexSlackRemainder M S pivots value plus minus i j = d.remainder (index i) (index j) := by
  simp only [complexSlackRemainder, RowsTables.remainder, Matrix.add_apply, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, complexDiagonal, Matrix.map_apply, pivotDiagonal,
    Matrix.diagonal_apply, ← input, ← base, ← pivotValue, ← plusCols, ← minusCols, pivot,
    Equiv.apply_eq_iff_eq, ite_and]
  rw [posIndex.sum_comp (fun c =>
    d.plusCols (pairCoord (index i) c) * star (d.plusCols (pairCoord (index j) c))),
    negIndex.sum_comp (fun c =>
    d.minusCols (pairCoord (index i) c) * star (d.minusCols (pairCoord (index j) c)))]

private theorem rowPositive (out : Tuple Tensor [RealNode.Vec n, RealNode.Mat n n,
    RealNode.Mat n n, RealNode.Vec n]) (h : allPositive [[n], [n,n], [n,n], [n]] out) (i : Fin n) :
    0 < out.get (.next (.next (.next .here))) (vecCoord i) := by
  cases out with | cons weight out =>
  cases out with | cons inputHermitian out =>
  cases out with | cons baseHermitian out =>
  cases out with | cons bound out =>
  exact h.2.2.2.1 (vecCoord i)

open Classical in
/-- Checks at every positive slack give the weighted row bound on the original indices. -/
theorem rowBound_of_checks {A B : Type} (D : ComplexNodeData A B) (E F : Matrix D.Index D.Index ℝ)
    (d : RowsTables n pos neg) (index : D.Index ≃ Fin n)
    (posIndex : D.Pos ≃ Fin pos) (negIndex : D.Neg ≃ Fin neg)
    (input : ∀ i j, d.input (pairCoord (index i) (index j)) = D.input i j)
    (base : ∀ i j, d.base (pairCoord (index i) (index j)) = D.base i j)
    (pivot : ∀ i, i ∈ D.pivot ↔ d.pivot (index i))
    (pivotValue : ∀ i, d.pivotValue (vecCoord (index i)) = D.pivotValue i)
    (plusCols : ∀ i c, d.plusCols (pairCoord (index i) (posIndex c)) = D.posColumns i c)
    (minusCols : ∀ i c, d.minusCols (pairCoord (index i) (negIndex c)) = D.negColumns i c)
    (errE : ∀ i j, d.E (pairCoord (index i) (index j)) = E i j)
    (errF : ∀ i j, d.F (pairCoord (index i) (index j)) = F i j)
    (weight : ∀ i, d.weight (vecCoord (index i)) = D.weight i)
    (radius : ∀ i, d.radius (vecCoord (index i)) = D.radius i)
    (checks : ∀ ε : ℝ, 0 < ε → allPositive [[n], [n,n], [n,n], [n]] (d.eval ε))
    (i : D.Index) :
    D.weight i * (haveI := D.indexFintype; ∑ j,
      (‖(haveI := D.posFintype; haveI := D.negFintype;
        complexSlackRemainder D.input D.base D.pivot D.pivotValue D.posColumns D.negColumns) i j‖
      + E i j + F i j) / D.weight j) ≤ D.radius i := by
  let _ : Fintype D.Index := D.indexFintype
  let _ : Fintype D.Pos := D.posFintype
  let _ : Fintype D.Neg := D.negFintype
  simp only [← weight, ← radius, ← errE, ← errF,
    remainder_eq d index posIndex negIndex _ _ _ _ _ _ input base pivot pivotValue plusCols minusCols]
  let cost (j : Fin n) := (‖d.remainder (index i) j‖ + d.E (pairCoord (index i) j) +
    d.F (pairCoord (index i) j)) / d.weight (vecCoord j)
  change d.weight (vecCoord (index i)) * ∑ j : D.Index, cost (index j) ≤ d.radius (vecCoord (index i))
  rw [index.sum_comp cost]
  apply sub_nonneg.mp
  apply (nonnegative_iff_positive_slack _).2
  intro ε hε
  have h := rowPositive _ (checks ε hε) (index i)
  rw [rowBound_eval] at h
  exact h

end
end AlpogeBuckmaster.Translation.ComplexNode
