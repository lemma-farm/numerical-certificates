import Certificate.AdjointDefectSecantSamples
import Certificate.PotentialCylEval

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure
open NumericalCertificates RealNode
noncomputable section

def extractColumn (j : Fin 3) : TensorMap [Mat 3 3] [Vec 3] :=
  tensorMap [A] =>
    letTensor out : Vec 3 := ∑ᵀ (i) over [A[i,b] as x] => δ[b,.integer j.val]*x;
    yieldTensors [out]

/-- One difference along each Cartesian axis, contracted against the matrix
column along that same axis. -/
def matrixDivergenceSecant (f : TensorMap [P,R0,Vec 3] [Mat 3 3]) :
    TensorMap (SecantQuery P) [Vec 3] :=
  PotentialEvaluation.sumVectors (fun b =>
    (fieldSecants (f.pipeMaps (extractColumn b))).pipeMaps (extractColumn b))
    (List.finRange 3)

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
