import Batteries.Tactic.OpenPrivate
import Certificate.ComplexNode

namespace AlpogeBuckmaster.Translation.ComplexNode
open NumericalCertificates RealNode
open private symmetry nonnegative from Certificate.RealNode

/-- The complex enclosure requires the same entrywise and symmetry checks on the
two real error matrices as the real enclosure. -/
def errorChecks (n : Nat) :
    TensorMap [Mat n n, Mat n n, R0] [Mat n n, Mat n n, Mat n n, Mat n n] :=
  tensorMap [E, F, ε] =>
    letTensor eNonneg : Mat n n := nonnegative E ε;
    letTensor eSymm : Mat n n := symmetry E ε;
    letTensor fNonneg : Mat n n := nonnegative F ε;
    letTensor fSymm : Mat n n := symmetry F ε;
    yieldTensors [eNonneg, eSymm, fNonneg, fSymm]

end AlpogeBuckmaster.Translation.ComplexNode
