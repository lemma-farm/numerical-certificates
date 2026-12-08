import Certificate.AdjointDefectLipschitz
import Certificate.PotentialEntries
import Certificate.PotentialCylEval

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure
open NumericalCertificates RealNode PotentialEvaluation ProfileField
noncomputable section

def generatorField (s : PotentialEntry.Layout P n k) (l : Fin k) :
    TensorMap [P,R0,Vec 3] [Vec 3] :=
  let g := s.generator l
  let data : TensorMap [P,R0,Vec 3] [P] := tensorMap [w,_σ,_y] => yieldTensors [w]
  let query : TensorMap [P,R0,Vec 3] [Vec g.chart.parameters,R0,Vec 3] :=
    tensorMap [_w,σ,y] =>
      letTensor zero : Vec g.chart.parameters := ∑ᵀ (i) over [] => 0;
      yieldTensors [zero,σ,y]
  ((data.pipeMaps g.data).pairMaps query).pipeMaps (ProfileField.evaluate g.chart (g.members.map CompactMember.rep))

def pinErrorData (P : TensorTy) : TensorMap [P,R0,Vec 3] [P] :=
  tensorMap [w,_σ,_y] => yieldTensors [w]

def pinErrorScale (j : Fin k) : TensorMap [Vec k, Vec 3] [Vec 3] :=
  tensorMap [c,v] =>
    letTensor out : Vec 3 := ∑ᵀ (i) over [v[i] as x,c[l] as a] => x*a*δ[l,.integer j.val];
    yieldTensors [out]

def pinErrorTerm (s : PotentialEntry.Layout P n k) (coef : TensorMap [P] [Vec k])
    (m : ℕ) (l : Fin k) : TensorMap [P,R0,Vec 3] [Vec 3] :=
  let difference := ((cylindricalField (PotentialEntry.cylindrical s l) m).pairMaps
    (generatorField s l)).pipeMaps subtractSample
  (((pinErrorData P).pipeMaps coef).pairMaps difference).pipeMaps (pinErrorScale l)

def pinErrorField (s : PotentialEntry.Layout P n k) (coef : TensorMap [P] [Vec k])
    (m : ℕ) : TensorMap [P,R0,Vec 3] [Vec 3] :=
  sumVectors (pinErrorTerm s coef m) (List.finRange k)

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
