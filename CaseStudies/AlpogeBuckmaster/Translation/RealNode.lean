import Auxiliary.RealNodeQuadratic
import Auxiliary.RealNodeRow
import Auxiliary.RealNodeSigns
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.RealNode
open NumericalCertificates Matrix Breakdown.CellCert.Finite Breakdown.CertCell.Certificate
noncomputable section
variable {n pos neg : ℕ}
attribute [local irreducible] NodeTables.eval

def decodeMatrix (coord : I ≃ Fin n) (a : Tensor (Mat n n)) : Matrix I I ℝ :=
  fun i j => a (pairCoord (coord i) (coord j))

/-- Decode the paper's real-node data using the same variable enumeration as the tree. -/
def NodeTables.decode {A B : Type} (d : NodeTables n pos neg) (coord : A ⊕ B ≃ Fin n) : RealNodeData A B where
  Pos := Fin pos
  posFintype := inferInstance
  input := decodeMatrix coord d.input
  base := decodeMatrix coord d.base
  pivotValue i := d.pivotValue (vecCoord (coord i))
  weight i := d.weight (vecCoord (coord i))
  radius i := d.radius (vecCoord (coord i))
  posColumns i c := d.plusCols (pairCoord (coord i) c)

private theorem positive_at {ss : List Shape} {s : Shape}
    {out : Tuple Tensor (ss.map fun t => ⟨.real, t⟩)} (h : allPositive ss out)
    (r : Slot (ss.map fun t => (⟨.real,t⟩ : TensorTy)) ⟨.real,s⟩) (u : Coord s) : 0 < out.get r u := by
  induction ss generalizing s with
  | nil => cases r
  | cons t ts ih =>
    cases out with | cons a out =>
    cases r with
    | here => exact h.1 u
    | next r => exact ih h.2 r u

private theorem symmetric_of_slack (coord : I ≃ Fin n) (a : Tensor (Mat n n))
    (h : ∀ i j ε, 0 < ε → 0 < ε - |a (pairCoord i j) - a (pairCoord j i)|) :
    (decodeMatrix coord a)ᵀ = decodeMatrix coord a := by
  ext i j
  change a (pairCoord (coord j) (coord i)) = a (pairCoord (coord i) (coord j))
  by_contra different
  let gap := a (pairCoord (coord j) (coord i)) - a (pairCoord (coord i) (coord j))
  have imposs := h (coord j) (coord i) |gap| (abs_pos.mpr (sub_ne_zero.mpr different))
  change 0 < |gap| - |gap| at imposs
  simp at imposs

private theorem quad_finite [Fintype I] (coord : I ≃ Fin n) (a : Matrix I I ℝ) (x : I → ℝ) :
    quadValue a x = ∑ i : Fin n, ∑ j : Fin n,
      x (coord.symm i) * a (coord.symm i) (coord.symm j) * x (coord.symm j) := by
  simp only [quadValue, dotProduct, Matrix.mulVec, Finset.mul_sum, ← mul_assoc]
  rw [← coord.symm.sum_comp (fun i => ∑ j : I, x i * a i j * x j)]
  exact Finset.sum_congr rfl fun i _ =>
    (coord.symm.sum_comp (fun j => x (coord.symm i) * a (coord.symm i) j * x j)).symm

private theorem rows_cols [Fintype I] [Fintype C] [DecidableEq I]
    (coord : I ≃ Fin n) (col : C ≃ Fin neg) (d : NodeTables n pos neg)
    (pivot : Finset I) (columns : Matrix I C ℝ) (i j : I)
    (owns : ∀ i, i ∈ pivot ↔ d.pivot (coord i))
    (negative : ∀ i c, d.minusCols (pairCoord (coord i) (col c)) = columns i c) :
    (slackRemainder (decodeMatrix coord d.input) (decodeMatrix coord d.base) pivot
      (fun i => d.pivotValue (vecCoord (coord i)))
      ((fun i c => d.plusCols (pairCoord (coord i) c)) : Matrix I (Fin pos) ℝ) columns) i j =
    d.remainder (coord i) (coord j) := by
  classical
  simp only [NodeTables.remainder, slackRemainder, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, decodeMatrix, pivotDiagonal, Matrix.diagonal_apply, ← negative]
  rw [col.sum_comp (fun c => d.minusCols (pairCoord (coord i) c) * d.minusCols (pairCoord (coord j) c))]
  simp only [Equiv.apply_eq_iff_eq, owns, ite_and]
  rfl

set_option maxHeartbeats 1500000 in
/-- The real-node residuals imply all eleven paper conditions on the linked tree node. -/
theorem passesRealNodeEnclosure {A B : Type} [Fintype A] [Fintype B]
    (T : Breakdown.CertCell.Certificate.SignedTree A B) (ν : T.Node) (d : NodeTables n pos neg)
    (coord : A ⊕ B ≃ Fin n) (col : T.Column ≃ Fin neg)
    (assembled : ∀ i j, d.assembled (pairCoord (coord i) (coord j)) = T.nodeInput ν i j)
    (front : ∀ i j, d.front (pairCoord (coord i) (coord j)) = T.front ν i j)
    (owns : ∀ i, i ∈ T.pivots ν ↔ d.pivot (coord i))
    (slack : ∀ i, d.treeSlack (vecCoord (coord i)) = T.slack ν i)
    (negative : ∀ i c, d.minusCols (pairCoord (coord i) (col c)) = T.nodeColumns ν i c)
    (checks : Checks d) :
    PassesRealNodeEnclosure T ν (d.decode coord) (decodeMatrix coord d.E) (decodeMatrix coord d.F) := by
  classical
  let _ : Fintype T.Column := T.columnFintype
  let o : Coord [] := fun i => Fin.elim0 i
  let z : Fin n → ℝ := fun _ => 0
  have pass (x : Fin n → ℝ) (ε : ℝ) (hε : 0 < ε) {s : Shape} :=
    positive_at (s := s) (checks x ε hε)
  constructor
  · intro x
    let y := x ∘ coord.symm
    have margin : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
        (y i * (d.assembled (pairCoord i j) - d.input (pairCoord i j)) * y j +
          |y i| * d.E (pairCoord i j) * |y j|) := by
      apply (nonnegative_iff_positive_slack _).2
      intro ε hε
      have h := pass y ε hε .here o
      rw [inputLower_eval, add_comm ε] at h
      exact h
    rw [quad_finite coord, quad_finite coord, quad_finite coord]
    simp only [NodeTables.decode, decodeMatrix, ← assembled, Equiv.apply_symm_apply]
    simp only [y, Function.comp_apply, mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib] at margin
    linarith only [margin]
  · apply symmetric_of_slack
    intro i j ε hε
    have h := pass z ε hε (.next .here) (pairCoord i j)
    rwa [inputSymm_eval] at h
  · apply symmetric_of_slack
    intro i j ε hε
    have h := pass z ε hε (.next (.next .here)) (pairCoord i j)
    rwa [baseSymm_eval] at h
  · intro i
    have h := pass z 1 zero_lt_one (.next (.next (.next .here))) (vecCoord (coord i))
    rwa [weight_eval] at h
  · intro i j
    apply (nonnegative_iff_positive_slack _).2
    intro ε hε
    have h := pass z ε hε (.next (.next (.next (.next .here)))) (pairCoord (coord i) (coord j))
    rwa [E_nonneg_eval, add_comm ε] at h
  · apply symmetric_of_slack
    intro i j ε hε
    have h := pass z ε hε (.next (.next (.next (.next (.next .here))))) (pairCoord i j)
    rwa [E_symm_eval] at h
  · intro i j
    apply (nonnegative_iff_positive_slack _).2
    intro ε hε
    have h := pass z ε hε (.next (.next (.next (.next (.next (.next .here)))))) (pairCoord (coord i) (coord j))
    rwa [F_nonneg_eval, add_comm ε] at h
  · apply symmetric_of_slack
    intro i j ε hε
    have h := pass z ε hε (.next (.next (.next (.next (.next (.next (.next .here))))))) (pairCoord i j)
    rwa [F_symm_eval] at h
  · intro i
    let D := d.decode coord
    let _ : Fintype D.Pos := D.posFintype
    let remainder := slackRemainder D.input D.base (T.pivots ν) D.pivotValue D.posColumns (T.nodeColumns ν)
    have remEntry (j : A ⊕ B) : remainder i j = d.remainder (coord i) (coord j) :=
      rows_cols coord col d (T.pivots ν) (T.nodeColumns ν) i j owns negative
    let cost (j : Fin n) :=
      (|d.remainder (coord i) j| + d.E (pairCoord (coord i) j) + d.F (pairCoord (coord i) j)) / d.weight (vecCoord j)
    change d.weight (vecCoord (coord i)) * ∑ j : A ⊕ B,
      (|remainder i j| + d.E (pairCoord (coord i) (coord j)) + d.F (pairCoord (coord i) (coord j))) /
        d.weight (vecCoord (coord j)) ≤ d.radius (vecCoord (coord i))
    simp_rw [remEntry]
    rw [coord.sum_comp cost]
    apply sub_nonneg.mp
    apply (nonnegative_iff_positive_slack _).2
    intro ε hε
    have h := pass z ε hε (.next (.next (.next (.next (.next (.next (.next (.next .here)))))))) (vecCoord (coord i))
    rwa [rowBound_eval, add_comm ε] at h
  · intro x
    let y := x ∘ coord.symm
    have margin : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
        (y i * (d.base (pairCoord i j) - (if i = j ∧ ¬d.pivot i then d.radius (vecCoord i) else 0) -
          d.front (pairCoord i j)) * y j + |y i| * d.F (pairCoord i j) * |y j|) := by
      apply (nonnegative_iff_positive_slack _).2
      intro ε hε
      have h := pass y ε hε (.next (.next (.next (.next (.next (.next (.next (.next (.next .here))))))))) o
      rw [frontUpper_eval, add_comm ε] at h
      exact h
    rw [quad_finite coord, quad_finite coord, quad_finite coord]
    simp only [NodeTables.decode, decodeMatrix, Matrix.sub_apply, ← front, pivotDiagonal,
      Matrix.diagonal_apply, Finset.mem_sdiff, Finset.mem_univ, true_and, owns, Equiv.apply_eq_iff_eq,
      Equiv.apply_symm_apply, ← ite_and]
    simp only [y, Function.comp_apply, mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib] at margin
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
    linarith only [margin]
  · intro i hi
    change T.slack ν i ≤ d.pivotValue (vecCoord (coord i)) - d.radius (vecCoord (coord i))
    rw [← slack]
    apply sub_nonneg.mp
    apply (nonnegative_iff_positive_slack _).2
    intro ε hε
    have h := pass z ε hε
      (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next .here)))))))))) (vecCoord (coord i))
    rwa [slackLe_eval d z ε (coord i) ((owns _).mp hi), add_comm ε] at h

end
end AlpogeBuckmaster.Translation.RealNode
