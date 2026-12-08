import Certificate.ComplexNode
import Certificate.DefectFields
import Certificate.ShiftEnclosure

namespace AlpogeBuckmaster.Translation.FarFieldVort

open NumericalCertificates DefectFields ComplexNode

private def alt (i a b : Expr V .int) : Expr V .real :=
  let x := Expr.toReal i
  let y := Expr.toReal a
  let z := Expr.toReal b
  (x-y)*(y-z)*(z-x)/2

/-- The Hessian axes are output, derivative direction, and curl direction. -/
private def vortStep (H : Slot Γ H3) : Step Γ J3 :=
  ∑ᵀ (i,j) over [H[b,j,a] as h] => alt i a b * h

def vortGradient : TensorMap [H3] [J3] :=
  tensorMap [H] =>
    letTensor grad : J3 := vortStep H;
    yieldTensors [grad]

private def frame (θ : Slot Γ R0) : Step Γ J3 :=
  ∑ᵀ (i,a) over [θ] =>
    δ[i,0]*(δ[a,0]*Expr.cos θ-δ[a,1]*Expr.sin θ) +
      δ[i,1]*(δ[a,0]*Expr.sin θ+δ[a,1]*Expr.cos θ) + δ[i,2]*δ[a,2]

private def applyMat (A : Slot Γ J3) (u : Slot Γ V3) : Step Γ V3 :=
  ∑ᵀ (i) over [A[i,j] as a, u[j] as x] => a*x

private def projectFrame (F : Slot Γ J3) (u : Slot Γ V3) : Step Γ V3 :=
  ∑ᵀ (b) over [F[i,b] as f, u[i] as x] => f*x

private def applyMean (M : Slot Γ (CMat 3 3)) (u : Slot Γ V3) : Step Γ V3 :=
  ∑ᵀ (a) over [M[a,b] as m, u[b] as x] => m.re*x

private def waveMargin (n d b ε : Slot Γ R0) : Step Γ R0 :=
  ∑ᵀ over [n,d,b,ε] => b*Expr.sqrt n-Expr.sqrt d+ε

/-- Subtract the real zero mode in the rotating orthonormal frame before taking
the Euclidean norm. The test direction is arbitrary in Cartesian coordinates. -/
def wave : TensorMap [H3, CMat 3 3, R0, V3, R0, R0] [R0] :=
  tensorMap [H,M,θ,u,b,ε] =>
    letTensor G : J3 := vortStep H;
    letTensor F : J3 := frame θ;
    letTensor x : V3 := projectFrame F u;
    letTensor m : V3 := applyMean M x;
    letTensor ref : V3 := applyMat F m;
    letTensor full : V3 := applyMat G u;
    letTensor n : R0 := ShiftEnclosure.normSq u;
    letTensor d : R0 := ShiftEnclosure.distance ref full;
    letTensor margin : R0 := waveMargin n d b ε;
    yieldTensors [margin]

private def complexAction (M : Slot Γ (CMat 3 3)) (u : Slot Γ (CVec 3)) : Step Γ (CVec 3) :=
  ∑ᵀ (i) over [M[i,j] as m, u[j] as x] => m*x

private def complexSquare (u : Slot Γ (CVec 3)) : Step Γ R0 :=
  ∑ᵀ over [u[i] as x] => x.re^2+x.im^2

private def meanMargin (n d b ε : Slot Γ R0) : Step Γ R0 :=
  ∑ᵀ over [n,d,b,ε] => b^2*n-d+ε

/-- The complex operator bound uses the full zero-mode coefficient table. -/
def mean : TensorMap [CMat 3 3, CVec 3, R0, R0] [R0] :=
  tensorMap [M,u,b,ε] =>
    letTensor x : CVec 3 := complexAction M u;
    letTensor n : R0 := complexSquare u;
    letTensor d : R0 := complexSquare x;
    letTensor margin : R0 := meanMargin n d b ε;
    yieldTensors [margin]

end AlpogeBuckmaster.Translation.FarFieldVort
