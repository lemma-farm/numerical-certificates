import Certificate.InstanceDataModel
import Certificate.CellMesh

namespace AlpogeBuckmaster.Translation.InstanceModel
open NumericalCertificates RealNode CellPolynomials

abbrev EvalInputs (s : Layout n) := [Data s,CellMesh.Data n,R0,Vec 3]

/-- Model, box endpoints, cylindrical radius, absolute height, upper-half flag,
unit azimuthal phase, and time. -/
abbrev EvalPrepared (s : Layout n) := [Data s,R0,R0,R0,R0,R0,R0,R0,C0,R0]

/-- The choice of unit phase on the axis agrees with the paper's argument
at zero. The upper-half flag includes height zero. -/
def prepareEval (s : Layout n) (K : Fin n) : TensorMap (EvalInputs s) (EvalPrepared s) :=
  tensorMap [w,walls,σ,y] =>
    letTensor rlo : R0 := CellRows.endpoint walls (CellMesh.wall K 0);
    letTensor rhi : R0 := CellRows.endpoint walls (CellMesh.wall K 1);
    letTensor zlo : R0 := CellRows.endpoint walls (CellMesh.wall K 2);
    letTensor zhi : R0 := CellRows.endpoint walls (CellMesh.wall K 3);
    letTensor plane : C0 := ∑ᵀ over [y[i] as a] => Expr.pair (δ[i,0]*a) (δ[i,1]*a);
    letTensor r : R0 := ∑ᵀ over [plane] => |plane|;
    letTensor z : R0 := ∑ᵀ over [y[i] as a] => δ[i,2]*a;
    letTensor az : R0 := ∑ᵀ over [z] => |z|;
    letTensor upper : R0 := ∑ᵀ over [z,az] => 1-(az-z)/(2*az);
    letTensor unit : C0 := ∑ᵀ over [plane,r] => Expr.pair (plane.re/r+(1-r/r)) (plane.im/r);
    yieldTensors [w,rlo,rhi,zlo,zhi,r,az,upper,unit,σ]

/-- Evaluate an integer azimuthal harmonic by a power of the unit phase. -/
def phaseValue (m : ℕ) (ι : ℤ × ℤ) : TensorMap [C0,R0] [C0] :=
  tensorMap [u,σ] =>
    letTensor out : C0 := ∑ᵀ over [u,σ] =>
      let a := 2*Expr.pi*Expr.toReal (.integer (2*ι.2-ι.1))*σ
      let v := if ι.1 < 0 then Expr.pair u.re (-u.im) else u
      v^(m*ι.1.natAbs)*Expr.pair (Expr.cos a) (Expr.sin a);
    yieldTensors [out]

end AlpogeBuckmaster.Translation.InstanceModel
