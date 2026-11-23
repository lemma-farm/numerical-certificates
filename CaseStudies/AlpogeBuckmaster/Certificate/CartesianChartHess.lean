import Certificate.CartesianChartJet

namespace AlpogeBuckmaster.Translation.ProfileKey
open NumericalCertificates RealNode

private def directionDot (y v : Slot Γ (Vec 3)) : Step Γ R0 :=
  ∑ᵀ over [y[i] as a, v[i] as b] => a*b

private def heightEntry (y : Slot Γ (Vec 3)) : Step Γ R0 :=
  ∑ᵀ over [y[i] as a] => δ[i,2]*a

private def chartHessInputs : TensorMap [Vec 3,Vec 3,Vec 3,R0,R0] [R0,R0,R0,R0,R0,R0,R0,R0] :=
  tensorMap [y,v,w,r,L] =>
    letTensor yv : R0 := directionDot y v;
    letTensor yw : R0 := directionDot y w;
    letTensor vw : R0 := directionDot v w;
    letTensor z : R0 := heightEntry y;
    letTensor vz : R0 := heightEntry v;
    letTensor wz : R0 := heightEntry w;
    yieldTensors [yv,yw,vw,z,vz,wz,r,L]

private def chartHessScalars : TensorMap [R0,R0,R0,R0,R0,R0,R0,R0] [R0,R0,R0,R0,R0,R0] :=
  tensorMap [yv,yw,vw,z,vz,wz,r,L] =>
    letTensor rv : R0 := ∑ᵀ over [yv,r] => yv/r;
    letTensor rw : R0 := ∑ᵀ over [yw,r] => yw/r;
    letTensor rvw : R0 := ∑ᵀ over [vw,rv,rw,r] => (vw-rv*rw)/r;
    letTensor tv : R0 := ∑ᵀ over [L,rv,r] => L*rv/(r+L)^2;
    letTensor tw : R0 := ∑ᵀ over [L,rw,r] => L*rw/(r+L)^2;
    letTensor xv : R0 := ∑ᵀ over [vz,r,z,rv] => (vz*r-z*rv)/r^2;
    letTensor xw : R0 := ∑ᵀ over [wz,r,z,rw] => (wz*r-z*rw)/r^2;
    letTensor tvw : R0 := ∑ᵀ over [L,rv,rw,rvw,r] =>
      L*rvw/(r+L)^2-2*L*rv*rw/(r+L)^3;
    letTensor xvw : R0 := ∑ᵀ over [wz,rv,vz,rw,z,rvw,xw,r] =>
      (wz*rv-vz*rw-z*rvw-xw*(2*r*rv))/r^2;
    yieldTensors [tv,xv,tw,xw,tvw,xvw]

/-- First and mixed directional derivatives of compact radius and height. -/
def cartesianChartHess : TensorMap [Vec 3,Vec 3,Vec 3,R0,R0] [R0,R0,R0,R0,R0,R0] :=
  chartHessInputs.pipeMaps chartHessScalars

private def logRadiusInputs : TensorMap [Vec 3,Vec 3,Vec 3,R0] [R0,R0,R0,R0] :=
  tensorMap [y,v,w,r] =>
    letTensor yv : R0 := directionDot y v;
    letTensor yw : R0 := directionDot y w;
    letTensor vw : R0 := directionDot v w;
    yieldTensors [yv,yw,vw,r]

private def logRadiusScalars : TensorMap [R0,R0,R0,R0] [R0,R0,R0] :=
  tensorMap [yv,yw,vw,r] =>
    letTensor lv : R0 := ∑ᵀ over [yv,r] => yv/r^2;
    letTensor lw : R0 := ∑ᵀ over [yw,r] => yw/r^2;
    letTensor lvw : R0 := ∑ᵀ over [vw,yv,yw,r] => vw/r^2-2*yv*yw/r^4;
    yieldTensors [lv,lw,lvw]

/-- First and mixed derivatives of the log radius used in the phase. -/
def cartesianLogRadiusHess : TensorMap [Vec 3,Vec 3,Vec 3,R0] [R0,R0,R0] :=
  logRadiusInputs.pipeMaps logRadiusScalars

private def planeDot (y v : Slot Γ (Vec 3)) : Step Γ R0 :=
  ∑ᵀ over [y[i] as a,v[i] as b] => (1-δ[i,2])*a*b

private def planeCross (y v : Slot Γ (Vec 3)) : Step Γ R0 :=
  ∑ᵀ over [y[i] as a,v[j] as b] => (δ[i,0]*δ[j,1]-δ[i,1]*δ[j,0])*a*b

private def angularInputs : TensorMap [Vec 3,Vec 3,Vec 3] [R0,R0,R0,R0,R0] :=
  tensorMap [y,v,w] =>
    letTensor q : R0 := planeDot y y;
    letTensor yv : R0 := planeDot y v;
    letTensor ycv : R0 := planeCross y v;
    letTensor ycw : R0 := planeCross y w;
    letTensor vcw : R0 := planeCross v w;
    yieldTensors [q,yv,ycv,ycw,vcw]

private def angularScalars : TensorMap [R0,R0,R0,R0,R0] [R0,R0,R0] :=
  tensorMap [q,yv,ycv,ycw,vcw] =>
    letTensor av : R0 := ∑ᵀ over [ycv,q] => ycv/q;
    letTensor aw : R0 := ∑ᵀ over [ycw,q] => ycw/q;
    letTensor avw : R0 := ∑ᵀ over [vcw,q,yv,ycw] => (vcw*q-ycw*(2*yv))/q^2;
    yieldTensors [av,aw,avw]

/-- Cartesian azimuth derivatives on the punctured plane. -/
def cartesianAngularHess : TensorMap [Vec 3,Vec 3,Vec 3] [R0,R0,R0] :=
  angularInputs.pipeMaps angularScalars

end AlpogeBuckmaster.Translation.ProfileKey
