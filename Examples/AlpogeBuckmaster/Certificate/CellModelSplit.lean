import Certificate.FarFieldVort
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.CellModelSplit
open NumericalCertificates RealNode DefectFields
open private alt applyMat waveMargin from Certificate.FarFieldVort

private def vectorMargin (d b ε : Slot Γ R0) : Step Γ R0 :=
  ∑ᵀ over [d,b,ε] => b - Expr.sqrt d + ε

/-- The vector remainder is tested in Cartesian components. -/
def vectorError : TensorMap [V3,V3,R0,R0] [R0] :=
  tensorMap [full,model,b,ε] =>
    letTensor d : R0 := ShiftEnclosure.distance model full;
    letTensor margin : R0 := vectorMargin d b ε;
    yieldTensors [margin]

/-- Testing all directions gives the operator norm of the matrix remainder. -/
def linearError : TensorMap [J3,J3,V3,R0,R0] [R0] :=
  tensorMap [full,model,u,b,ε] =>
    letTensor a : V3 := applyMat full u;
    letTensor c : V3 := applyMat model u;
    letTensor n : R0 := ShiftEnclosure.normSq u;
    letTensor d : R0 := ShiftEnclosure.distance c a;
    letTensor margin : R0 := waveMargin n d b ε;
    yieldTensors [margin]

private def curlStep (G : Slot Γ J3) : Step Γ V3 :=
  ∑ᵀ (i) over [G[b,a] as h] => alt i a b * h

def curl : TensorMap [J3] [V3] :=
  tensorMap [G] =>
    letTensor v : V3 := curlStep G;
    yieldTensors [v]

private def strainStep (G : Slot Γ J3) : Step Γ J3 :=
  ∑ᵀ (i,j) over [G[i,j] as a,G[j,i] as b] => (a+b)/2

def strain : TensorMap [J3] [J3] :=
  tensorMap [G] =>
    letTensor A : J3 := strainStep G;
    yieldTensors [A]

def vorticityError : TensorMap [J3,V3,R0,R0] [R0] :=
  pipeMaps (pairMaps (pipeMaps (tensorMap [G,_m,_b,_ε] => yieldTensors [G]) curl)
    (tensorMap [_G,m,b,ε] => yieldTensors [m,b,ε])) vectorError

def strainError : TensorMap [J3,J3,V3,R0,R0] [R0] :=
  pipeMaps (pairMaps (pipeMaps (tensorMap [G,_m,_u,_b,_ε] => yieldTensors [G]) strain)
    (tensorMap [_G,m,u,b,ε] => yieldTensors [m,u,b,ε])) linearError

def vortGradientError : TensorMap [H3,J3,V3,R0,R0] [R0] :=
  pipeMaps (pairMaps (pipeMaps (tensorMap [H,_m,_u,_b,_ε] => yieldTensors [H]) FarFieldVort.vortGradient)
    (tensorMap [_H,m,u,b,ε] => yieldTensors [m,u,b,ε])) linearError

/-- The ordinary reference coefficients supply the full velocity at the same
time and point as the cell model's supplied value. -/
def referenceVelocityError (s : ShiftEnclosure.Layout) :
    TensorMap [ShiftEnclosure.Data s,R0,V3,V3,R0,R0] [R0] :=
  let q : TensorMap [ShiftEnclosure.Data s,R0,V3,V3,R0,R0]
      [ShiftEnclosure.Data s,Vec s.chart.parameters,R0,V3] :=
    tensorMap [w,σ,y,_v,_b,_ε] =>
      letTensor z : Vec s.chart.parameters := ∑ᵀ (i) over [] => 0;
      yieldTensors [w,z,σ,y]
  pipeMaps (pairMaps (pipeMaps q (ShiftEnclosure.referenceField s))
    (tensorMap [_w,_σ,_y,v,b,ε] => yieldTensors [v,b,ε])) vectorError

end AlpogeBuckmaster.Translation.CellModelSplit
