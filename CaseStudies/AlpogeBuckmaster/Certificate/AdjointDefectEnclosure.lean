import Certificate.AdjointEnclosureRadial

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode

abbrev Tests (k : ℕ) := [R0, Vec k, R0, Vec 3]

/-- A scalar energy is sampled by a vector whose squared norm is that energy.
The radial geometry may be shared by every row. -/
structure EnergyLayout (P : TensorTy) (m k : ℕ) where
  knots : TensorMap [P] [Vec (m+2)]
  heights : TensorMap [P] [Vec (m+2)]
  bound : TensorMap [P] [R0]
  sample : TensorMap [P, Vec k, R0, Vec 3] [Vec 3]

def energyArgs (s : EnergyLayout P m k) :
    TensorMap (P :: Tests k) [Vec (m+2), Vec (m+2), R0, R0, Vec 3, Vec 3, R0] :=
  let data : TensorMap (P :: Tests k) [P] := tensorMap [w,_ε,_q,_σ,_y] => yieldTensors [w]
  let query : TensorMap (P :: Tests k) [P, Vec k, R0, Vec 3] :=
    tensorMap [w,_ε,q,σ,y] => yieldTensors [w,q,σ,y]
  let point : TensorMap (P :: Tests k) [Vec 3] := tensorMap [_w,_ε,_q,_σ,y] => yieldTensors [y]
  let slack : TensorMap (P :: Tests k) [R0] := tensorMap [_w,ε,_q,_σ,_y] => yieldTensors [ε]
  let columns := (data.pipeMaps s.knots).pairMaps (data.pipeMaps s.heights)
  let caps := (data.pipeMaps s.bound).pairMaps (data.pipeMaps s.bound)
  ((columns.pairMaps caps).pairMaps point).pairMaps ((query.pipeMaps s.sample).pairMaps slack)

def energyCertificate (s : EnergyLayout P m k) : Certificate P (Tests k) where
  premise := ⟨[[]], tensorMap [_w,ε,_q,_σ,_y] => yieldTensors [ε]⟩
  conclusion := ⟨[[m+2],[],[],[],[]], (energyArgs s).pipeMaps (AdjointEnclosure.radialChecks m 2)⟩

/-- A finite diagonal bound for the free-coordinate dual terms. Active
weights are tested strictly, and their squared charges share one cap. -/
def freeBudget (k : ℕ) : TensorMap [Vec k,Vec k,R0,R0] [Vec k,R0,R0] :=
  tensorMap [weight,dual,cap,ε] =>
    letTensor charge : R0 := ∑ᵀ over [weight[i] as a,dual[i] as d] => a*d^2;
    letTensor capSign : R0 := ∑ᵀ over [cap,ε] => cap+ε;
    letTensor margin : R0 := ∑ᵀ over [cap,charge,ε] => cap^2-charge+ε;
    yieldTensors [weight,capSign,margin]

/-- The norm charged for a pin coefficient vector is its Euclidean norm. -/
def pinBudget (k : ℕ) : TensorMap [Vec k,R0,R0] [R0,R0] :=
  tensorMap [coef,cap,ε] =>
    letTensor charge : R0 := ∑ᵀ over [coef[i] as c] => c^2;
    letTensor sign : R0 := ∑ᵀ over [cap,ε] => cap+ε;
    letTensor margin : R0 := ∑ᵀ over [cap,charge,ε] => cap^2-charge+ε;
    yieldTensors [sign,margin]

end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
