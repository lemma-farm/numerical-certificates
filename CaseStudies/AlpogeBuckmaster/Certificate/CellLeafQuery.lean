import Certificate.CellCover
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.CellLeafQuery
open NumericalCertificates RealNode
open private minR maxR from Certificate.CellCover

private def unitClip (x : Expr V .real) := minR 1 (maxR 0 x)

def project (wall : Slot Γ (Vec 4)) (seed : Slot Γ R0) (lo hi : Fin 4) : Step Γ R0 :=
  ∑ᵀ over [wall[i] as x,seed] =>
    let t := unitClip seed
    (δ[i, .integer lo.val] * (1-t) + δ[i, .integer hi.val] * t) * x

def radialFactor (wall : Slot Γ (Vec 4)) (r : Slot Γ R0) : Step Γ R0 :=
  ∑ᵀ over [wall[i] as lo,r] =>
    let offAxis := lo/lo
    δ[i,0] * (offAxis*r + (1-offAxis)*(r/r))

def coordinates : TensorMap [Vec 4,R0,R0] [R0,R0,R0] :=
  tensorMap [wall,u,v] =>
    letTensor r : R0 := project wall u 0 1;
    letTensor z : R0 := project wall v 2 3;
    letTensor rHat : R0 := radialFactor wall r;
    yieldTensors [r,z,rHat]

/-- The two real seeds range independently. Each is clipped to the unit
interval and interpolated between the corresponding walls. -/
def query (walls : TensorMap [P] [Vec 4]) : TensorMap [P,R0,R0] [R0,R0,R0] :=
  let data : TensorMap [P,R0,R0] [P] := tensorMap [w,_u,_v] => yieldTensors [w]
  let seeds : TensorMap [P,R0,R0] [R0,R0] := tensorMap [_w,u,v] => yieldTensors [u,v]
  ((data.pipeMaps walls).pairMaps seeds).pipeMaps coordinates

/-- At zero radius only the positive slack is required. Division uses the
same total field operation as the paper's radial factor. -/
def maskMargin : TensorMap [R0,R0,R0] [R0] :=
  tensorMap [r,margin,ε] =>
    letTensor test : R0 := ∑ᵀ over [r,margin,ε] =>
      let active := Expr.div r r
      active*margin + Expr.sub (Expr.toReal (.integer 1)) active * ε;
    yieldTensors [test]

end AlpogeBuckmaster.Translation.CellLeafQuery
