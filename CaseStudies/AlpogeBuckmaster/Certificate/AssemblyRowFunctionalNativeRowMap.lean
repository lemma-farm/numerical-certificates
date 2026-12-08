import Certificate.TreeCandidateProgramTools
import Certificate.TreeGaugeKernel

namespace AlpogeBuckmaster.Translation.AssemblyRows.RowMapProgram
open NumericalCertificates RealNode ComplexNode TreeCandidate.Program

/-- Compare the rectangular row table and compiled quadrature before restricting
the remainder to the tree's retained coordinates. -/
def difference (r c : ℕ) : TensorMap [CMat r c, CMat r c] [CMat r c] :=
  tensorMap [raw, exactRow] =>
    letTensor remainder : CMat r c := ∑ᵀ (i,j) over [raw[i,j] as a, exactRow[i,j] as b] => a - b;
    yieldTensors [remainder]

def onRange (raw exactRow : Values P (CMat r c)) (range : Values P (CMat c t)) :
    Values P (CMat r t) :=
  (((raw.pairMaps exactRow).pipeMaps (difference r c)).pairMaps range).pipeMaps (TreeGauge.complexProduct r c t)

def check (raw exactRow : Values P (CMat r c)) (range : Values P (CMat c t)) :
    Region P (Tests 0) :=
  fromKernel (ss := [[r,t]]) ((static (onRange raw exactRow range)).pairMaps slack) (TreeGauge.zeroEntries r t)

end AlpogeBuckmaster.Translation.AssemblyRows.RowMapProgram
