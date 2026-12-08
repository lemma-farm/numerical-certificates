import Translation.CellReductionJoin
import Translation.CellCalculusLayout

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates
noncomputable section

/-- The positive degree test reads the finite labels of the native mesh. -/
def positiveDegreeCertificate (s : RowShift.Layout n) (P : TensorTy) : Certificate P [] where
  premise := ⟨[], .ret .nil⟩
  conclusion := ⟨[[]], tensorMap [_w] =>
    letTensor margin : R0 := ∑ᵀ over [] => Expr.toReal (.integer (if CellCalculusLayout.positiveDegrees s then 1 else 0));
    yieldTensors [margin]⟩

/-- Include the metadata check on the same candidate, with its own empty query
so recovery of the degree condition is independent of the base premise. -/
def withPositiveDegrees (s : RowShift.Layout n) (base : Certificate P T) :
    Certificate P (JointTests T []) :=
  join (identityView P) (identityView P) base (positiveDegreeCertificate s P)

def beforePositiveDegrees (s : RowShift.Layout n) (base : Certificate P T)
    (w : (withPositiveDegrees s base).witness) : base.witness :=
  firstWitness _ _ _ _ w

theorem beforePositiveDegrees_val (s : RowShift.Layout n) (base : Certificate P T)
    (w : (withPositiveDegrees s base).witness) :
    (beforePositiveDegrees s base w).val = w.val := rfl

theorem positiveDegrees_of_witness (s : RowShift.Layout n) (base : Certificate P T)
    (w : (withPositiveDegrees s base).witness) : CellCalculusLayout.positiveDegrees s := by
  let u : (positiveDegreeCertificate s P).witness := lastWitness _ _ _ _ w
  have h := (u.property .nil trivial).1 (fun i => Fin.elim0 i)
  change 0 < ((if CellCalculusLayout.positiveDegrees s then 1 else 0 : ℤ) : ℝ) at h
  by_contra hdeg
  simp [hdeg] at h

end
end AlpogeBuckmaster.Translation.CellReduction
