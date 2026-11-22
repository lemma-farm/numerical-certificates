import PaperDefinitions
import Certificate.JetSpline

namespace AlpogeBuckmaster.Translation.JetSpline
open NumericalCertificates RealNode Breakdown.CertCell.GivenShape
noncomputable section

private def read (w : Tensor (Vec n)) (k : Nat) : ℝ :=
  if hk : k < n then w (Fin.cases ⟨k,hk⟩ (fun j => Fin.elim0 j)) else 0

def Axis.index (a : Axis) : JetDof → Option Nat
  | .node i p => if i ≤ a.cells ∧ p < a.depth then some (i*a.depth+p) else none
  | .bubble i s => if i < a.cells ∧ s < a.bubbles then some (a.nodes+i*a.bubbles+s) else none

def Axis.decode (a : Axis) (w : Tensor (Vec n)) (offset : Nat) : JetAxis :=
  ⟨List.ofFn (fun i : Fin (a.cells+1) => read w (offset+i.val)), a.depth, a.bubbles⟩

/-- Construct the paper's jet from a finite witness. Invalid source degrees of
freedom are zero even if their naive flattened addresses would alias valid ones. -/
def decode (t x : Axis) (w : Tensor (Data t x)) : Breakdown.CertCell.GivenShape.JetSpline where
  tAxis := t.decode w 0
  xAxis := x.decode w (t.cells+1)
  coef p q := match t.index p, x.index q with
    | some i, some j =>
      let k := (t.cells+1)+(x.cells+1)+2*(i*x.width+j)
      ⟨read w k, read w (k+1)⟩
    | _, _ => 0

theorem decode_unsupported (w : Tensor (Data t x)) (p q : JetDof)
    (h : t.index p = none ∨ x.index q = none) : (decode t x w).coef p q = 0 := by
  rcases h with h | h
  · simp [decode, h]
  · cases ht : t.index p <;> simp [decode, h, ht]

/-- The author's finite support and the bounds used for packed addresses agree. -/
theorem index_isSome_iff (a : Axis) (w : Tensor (Vec n)) (offset : Nat) (p : JetDof) :
    (a.index p).isSome = true ↔ p ∈ (a.decode w offset).dofs := by
  classical
  cases p with
  | node i k =>
    simp [Axis.index, Axis.decode, JetAxis.dofs, Breakdown.CellCert.GivenFields.cellCount]
  | bubble i k =>
    simp [Axis.index, Axis.decode, JetAxis.dofs, Breakdown.CellCert.GivenFields.cellCount]

end
end AlpogeBuckmaster.Translation.JetSpline
