import Certificate.VelocityProduct
import Certificate.ShiftEnclosure

namespace AlpogeBuckmaster.Translation.VelocityChart

open NumericalCertificates RealNode
open VelocityProduct (Frame FrameJet)

private def dot (a b : Slot Γ (Vec 3)) : Step Γ R0 :=
  ∑ᵀ over [a[i] as x,b[i] as y] => x*y

private def radiusReciprocalJet : TensorMap [Vec 3,Vec 3,Vec 3] [R0,R0,R0,R0] :=
  tensorMap [y,v,w] =>
    letTensor square : R0 := ShiftEnclosure.normSq y;
    letTensor R : R0 := ∑ᵀ over [square] => Expr.sqrt square;
    letTensor yv : R0 := dot y v;
    letTensor yw : R0 := dot y w;
    letTensor vw : R0 := dot v w;
    letTensor inv : R0 := ∑ᵀ over [R] => 1/R;
    letTensor invV : R0 := ∑ᵀ over [yv,R] => -yv/R^3;
    letTensor invW : R0 := ∑ᵀ over [yw,R] => -yw/R^3;
    letTensor invVW : R0 := ∑ᵀ over [yv,yw,vw,R] => 3*yv*yw/R^5-vw/R^3;
    yieldTensors [inv,invV,invW,invVW]

private def radialVectorJet : TensorMap [Vec 3,Vec 3,Vec 3,R0,R0,R0,R0] [Vec 3,Vec 3,Vec 3,Vec 3] :=
  tensorMap [y,v,w,R,Rv,Rw,Rvw] =>
    letTensor a : Vec 3 := ∑ᵀ (i) over [y[i] as x,R] => x*R;
    letTensor av : Vec 3 := ∑ᵀ (i) over [y[i] as x,v[i] as d,R,Rv] => d*R+x*Rv;
    letTensor aw : Vec 3 := ∑ᵀ (i) over [y[i] as x,w[i] as d,R,Rw] => d*R+x*Rw;
    letTensor avw : Vec 3 := ∑ᵀ (i) over [y[i] as x,v[i] as d,w[i] as e,Rv,Rw,Rvw] =>
      d*Rw+e*Rv+x*Rvw;
    yieldTensors [a,av,aw,avw]

private def coordinate (a : Slot Γ (Vec 3)) (i : Fin 3) : Step Γ R0 :=
  ∑ᵀ over [a[j] as x] => x * δ[j,.integer i.val]

private def frameColumn (a p : Slot Γ (Vec 3)) (a0 a1 : Slot Γ R0) (origin : ℤ) : Step Γ Frame :=
  ∑ᵀ (i,j) over [a[i] as A,a0,a1,p[i] as P] =>
    δ[j,0]*A + δ[j,1]*(P-Expr.toReal (.integer origin)*δ[i,2]) +
      δ[j,2]*(-δ[i,0]*a1+δ[i,1]*a0)

private def oneFrame (origin : ℤ) : TensorMap [Vec 3,Vec 3] [Frame] :=
  tensorMap [a,p] =>
    letTensor a0 : R0 := coordinate a 0;
    letTensor a1 : R0 := coordinate a 1;
    letTensor F : Frame := frameColumn a p a0 a1 origin;
    yieldTensors [F]

private abbrev RadialJet := [Vec 3,Vec 3,Vec 3,Vec 3]

private def polarValue : TensorMap RadialJet [Vec 3,Vec 3] :=
  tensorMap [a,_av,_aw,_avw] =>
    letTensor a2 : R0 := coordinate a 2;
    letTensor p : Vec 3 := ∑ᵀ (i) over [a2,a[i] as A] => a2*A;
    yieldTensors [a,p]

private def firstProduct : TensorMap [Vec 3,Vec 3] [Vec 3,Vec 3] :=
  tensorMap [a,d] =>
    letTensor a2 : R0 := coordinate a 2;
    letTensor d2 : R0 := coordinate d 2;
    letTensor p : Vec 3 := ∑ᵀ (i) over [a2,a[i] as A,d2,d[i] as D] => d2*A+a2*D;
    yieldTensors [d,p]

private def polarFirst (vDirection : Bool) : TensorMap RadialJet [Vec 3,Vec 3] :=
  let project : TensorMap RadialJet [Vec 3,Vec 3] :=
    if vDirection then tensorMap [a,av,_aw,_avw] => yieldTensors [a,av]
    else tensorMap [a,_av,aw,_avw] => yieldTensors [a,aw]
  project.pipeMaps firstProduct

private def polarMixed : TensorMap RadialJet [Vec 3,Vec 3] :=
  tensorMap [a,av,aw,avw] =>
    letTensor a2 : R0 := coordinate a 2;
    letTensor av2 : R0 := coordinate av 2;
    letTensor aw2 : R0 := coordinate aw 2;
    letTensor avw2 : R0 := coordinate avw 2;
    letTensor p : Vec 3 := ∑ᵀ (i) over [a2,a[i] as A,av2,av[i] as V,
      aw2,aw[i] as W,avw2,avw[i] as X] => avw2*A+aw2*V+av2*W+a2*X;
    yieldTensors [avw,p]

private def liftRadialFrame : TensorMap RadialJet FrameJet :=
  (polarValue.pipeMaps (oneFrame 1)).pairMaps <|
    ((polarFirst true).pipeMaps (oneFrame 0)).pairMaps <|
      ((polarFirst false).pipeMaps (oneFrame 0)).pairMaps <|
        polarMixed.pipeMaps (oneFrame 0)

/-- The Cartesian frame and its directional jets in both fixed directions. -/
def frameJetMap : TensorMap [Vec 3,Vec 3,Vec 3] FrameJet :=
  let keep : TensorMap [Vec 3,Vec 3,Vec 3] [Vec 3,Vec 3,Vec 3] :=
    tensorMap [y,v,w] => yieldTensors [y,v,w]
  (keep.pairMaps radiusReciprocalJet).pipeMaps (radialVectorJet.pipeMaps liftRadialFrame)

end AlpogeBuckmaster.Translation.VelocityChart
