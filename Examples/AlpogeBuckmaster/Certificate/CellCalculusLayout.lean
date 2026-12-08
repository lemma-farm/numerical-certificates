import Certificate.RowShift

namespace AlpogeBuckmaster.Translation.CellCalculusLayout
open NumericalCertificates

/-- The cell-calculus side degrees are positive on every resolved label. -/
def positiveDegrees (s : RowShift.Layout n) : Prop :=
  ∀ i : Fin n, ∀ ι ∈ (s.mesh.cells i).resolved, 1 ≤ ((s.mesh.cells i).degree ι).1

instance (s : RowShift.Layout n) : Decidable (positiveDegrees s) := by
  unfold positiveDegrees
  infer_instance

def degreeCheck (s : RowShift.Layout n) : Region (RowShift.Data s) (RowShift.Tests s) :=
  ⟨[[]], tensorMap [_w,_ε,_r,_z,_v,_q,_σ,_y,_h] =>
    letTensor pass : R0 := ∑ᵀ over [] => Expr.toReal (.integer (if positiveDegrees s then 1 else 0));
    yieldTensors [pass]⟩

/-- The positive side-degree test uses the same mesh and labels as the rows. -/
def certificate (s : RowShift.Layout n) : Certificate (RowShift.Data s) (RowShift.Tests s) where
  premise := (RowShift.certificate s).premise
  conclusion := (RowShift.certificate s).conclusion.inter (degreeCheck s)

end AlpogeBuckmaster.Translation.CellCalculusLayout
