import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.TreeRowReason
open NumericalCertificates RealNode

/-- Check that each source precedes the target and is available. -/
def rankResiduals (count : Nat) :
    TensorMap [Flags count, Flags count, ⟨.int,[]⟩] [Vec count, Vec count] :=
  tensorMap [rank, active, target] =>
    letTensor earlier : Vec count := ∑ᵀ (i) over [rank[i] as n, target] => Expr.toReal (target - n);
    letTensor ready : Vec count := ∑ᵀ (i) over [active[i] as b] => Expr.toReal b;
    yieldTensors [earlier, ready]

end AlpogeBuckmaster.Translation.TreeRowReason
