import Certificate.ProfileKey

namespace AlpogeBuckmaster.Translation.ProfileKey
open NumericalCertificates RealNode

def cartesianLogRadius : TensorMap [Vec 3,R0,R0] [Vec 3] :=
  tensorMap [y,r,_L] =>
    letTensor d : Vec 3 := ∑ᵀ (j) over [y[j] as z,r] => z/r^2;
    yieldTensors [d]

def cartesianRadialChart : TensorMap [Vec 3,R0,R0] [Vec 3] :=
  tensorMap [y,r,L] =>
    letTensor d : Vec 3 := ∑ᵀ (j) over [y[j] as z,r,L] => L*(z/r)/(r+L)^2;
    yieldTensors [d]

def cartesianHeightChart : TensorMap [Vec 3,R0,R0] [Vec 3] :=
  tensorMap [y,r,_L] =>
    letTensor z : R0 := ∑ᵀ over [y[i] as a] => δ[i,2]*a;
    letTensor d : Vec 3 := ∑ᵀ (j) over [y[j] as a,z,r] => (δ[j,2]*r-z*(a/r))/r^2;
    yieldTensors [d]

def cartesianAngularChart : TensorMap [Vec 3,R0,R0] [Vec 3] :=
  tensorMap [y,_r,_L] =>
    letTensor planeSq : R0 := ∑ᵀ over [y[i] as z] => (1-δ[i,2])*z^2;
    letTensor d : Vec 3 := ∑ᵀ (j) over [y[i] as a,planeSq] =>
      (δ[j,1]*δ[i,0]-δ[j,0]*δ[i,1])*a/planeSq;
    yieldTensors [d]

/-- Cartesian derivatives of log radius, compact radius, height ratio and
the azimuthal angle. The last vector is used with an integer angular character. -/
def cartesianChartJet : TensorMap [Vec 3,R0,R0] [Vec 3,Vec 3,Vec 3,Vec 3] :=
  pairMaps cartesianLogRadius
    (pairMaps cartesianRadialChart (pairMaps cartesianHeightChart cartesianAngularChart))

end AlpogeBuckmaster.Translation.ProfileKey
