import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.PotentialEvaluation
open NumericalCertificates RealNode

abbrev C0 : TensorTy := ⟨.complex,[]⟩

def planeCoords : TensorMap [Vec 3] [C0,R0] :=
  tensorMap [y] =>
    letTensor plane : C0 := ∑ᵀ over [y[i] as z] => Expr.pair (δ[i,0]*z) (δ[i,1]*z);
    letTensor height : R0 := ∑ᵀ over [y[i] as z] => δ[i,2]*z;
    yieldTensors [plane,height]

/-- At the rotation axis this returns the unit character at angle zero,
which is also the authors' convention for complex argument. -/
def normalizePlane : TensorMap [C0,R0] [R0,R0,C0] :=
  tensorMap [plane,height] =>
    letTensor radius : R0 := ∑ᵀ over [plane] => |plane|;
    letTensor direction : C0 := ∑ᵀ over [plane,radius] =>
      Expr.pair (plane.re/radius+1-radius/radius) (plane.im/radius);
    yieldTensors [radius,height,direction]

def cylindricalCoords : TensorMap [Vec 3] [R0,R0,C0] :=
  planeCoords.pipeMaps normalizePlane

/-- Cartesian entries of the selected cylindrical frame column. -/
def frame (a : Fin 3) : TensorMap [C0] [Vec 3] :=
  tensorMap [u] =>
    letTensor column : Vec 3 := ∑ᵀ (i) over [u] =>
      if a.val = 0 then δ[i,0]*u.re + δ[i,1]*u.im
      else if a.val = 1 then -δ[i,0]*u.im + δ[i,1]*u.re else δ[i,2];
    yieldTensors [column]

/-- Exact time and azimuthal character. Both frequencies are static labels. -/
def character (time angle : ℤ) : TensorMap [C0,R0] [C0] :=
  tensorMap [u,σ] =>
    letTensor out : C0 := ∑ᵀ over [u,σ] =>
      let θ := 2*Expr.pi*Expr.toReal (.integer time)*σ
      let p := if angle < 0 then Expr.pair u.re (-u.im) else u
      p^angle.natAbs * Expr.pair (Expr.cos θ) (Expr.sin θ);
    yieldTensors [out]

end AlpogeBuckmaster.Translation.PotentialEvaluation
