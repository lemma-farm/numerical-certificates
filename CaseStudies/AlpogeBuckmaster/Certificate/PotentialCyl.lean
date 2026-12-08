import Batteries.Tactic.OpenPrivate
import Certificate.JetSpline

namespace AlpogeBuckmaster.Translation.PotentialCyl

open NumericalCertificates RealNode
open JetSpline (Axis)
open private gaps from Certificate.JetSpline

structure SplineLayout (P : TensorTy) where
  t : Axis
  x : Axis
  data : TensorMap [P] [JetSpline.Data t x]
  tCut : Fin (t.cells + 1)
  xLo : Fin (x.cells + 1)
  xHi : Fin (x.cells + 1)

/-- One shared mesh radius and support radius for every component of the pin field. -/
structure Layout (P : TensorTy) where
  meshRadius : TensorMap [P] [R0]
  support : TensorMap [P] [R0]
  labels : List (ℤ × ℤ)
  amp : (ℤ × ℤ) → Fin 3 → SplineLayout P

private def parent (P : TensorTy) : TensorMap [P, R0] [P] :=
  tensorMap [w, _ε] => yieldTensors [w]

private def slack (P : TensorTy) : TensorMap [P, R0] [R0] :=
  tensorMap [_w, ε] => yieldTensors [ε]

private def radiusArgs (s : Layout P) : TensorMap [P, R0] [R0, R0] :=
  (parent P).pipeMaps (s.meshRadius.pairMaps s.support)

private def radiusChecks (s : Layout P) : Region P [R0] :=
  ⟨[[], []], (radiusArgs s).pipeMaps (tensorMap [r, s] =>
    letTensor difference : R0 := ∑ᵀ over [r, s] => r - s;
    yieldTensors [s, difference])⟩

private def endpoint (w : Slot Γ (Vec n)) (i : ℕ) (sign : ℤ) (v ε : Slot Γ R0) : Step Γ R0 :=
  ∑ᵀ over [w[j] as u, v, ε] => δ[j, .integer i] * (ε - |u - Expr.toReal (.integer sign) * v|)

private def meshGaps (t x : Axis) : TensorMap [JetSpline.Data t x, R0, R0, R0] [Vec t.cells, Vec x.cells] :=
  tensorMap [w, _ε, _r, _s] =>
    letTensor tk : Vec (t.cells+1) := JetSpline.knots t 0 w;
    letTensor xk : Vec (x.cells+1) := JetSpline.knots x (t.cells+1) w;
    letTensor tg : Vec t.cells := gaps t tk;
    letTensor xg : Vec x.cells := gaps x xk;
    yieldTensors [tg, xg]

private def endpointProgram (t x : Axis) (i : ℕ) (sign : ℤ) (support : Bool) :
    TensorMap [JetSpline.Data t x, R0, R0, R0] [R0] :=
  tensorMap [w, ε, r, s] =>
    letTensor margin : R0 := endpoint w i sign (if support then s else r) ε;
    yieldTensors [margin]

private def endpoints (t x : Axis) (tCut : Fin (t.cells+1)) (xLo xHi : Fin (x.cells+1)) :
    TensorMap [JetSpline.Data t x, R0, R0, R0] [R0, R0, R0, R0, R0, R0, R0] :=
  (endpointProgram t x 0 0 false).pairMaps (
  (endpointProgram t x t.cells 1 false).pairMaps (
  (endpointProgram t x (t.cells+1) (-1) false).pairMaps (
  (endpointProgram t x (t.cells+1+x.cells) 1 false).pairMaps (
  (endpointProgram t x tCut.val 1 true).pairMaps (
  (endpointProgram t x (t.cells+1+xLo.val) (-1) true).pairMaps
    (endpointProgram t x (t.cells+1+xHi.val) 1 true))))))

private def outside (lo hi i : ℕ) : Bool := decide (i ≤ lo ∨ hi ≤ i)

private def radialForbidden (a : Axis) (cut d : ℕ) : Bool :=
  if d < a.nodes then decide (cut ≤ d / a.depth)
  else decide (cut ≤ (d-a.nodes) / a.bubbles)

/-- A height bubble is tested when both of its endpoints lie outside the open support interval. -/
private def heightForbidden (a : Axis) (lo hi d : ℕ) : Bool :=
  if d < a.nodes then outside lo hi (d / a.depth)
  else
    let i := (d-a.nodes) / a.bubbles
    outside lo hi i && outside lo hi (i+1)

private def indexMask (n : ℕ) (blocked : ℕ → Bool) (d : Expr V .int) : Expr V .real :=
  Expr.sumRange n (fun i => if blocked i then δ[d, .integer i] else 0)

private def zeroMargin (t x : Axis) (tCut xLo xHi : ℕ)
    (c : Slot Γ ⟨.complex,[t.width,x.width]⟩) (ε : Slot Γ R0) : Step Γ (Mat t.width x.width) :=
  ∑ᵀ (i,j) over [c[i,j] as z, ε] =>
    ε - (indexMask t.width (radialForbidden t tCut) i +
      indexMask x.width (heightForbidden x xLo xHi) j) * |z|

private def zeroChecks (t x : Axis) (tCut xLo xHi : ℕ) :
    TensorMap [JetSpline.Data t x, R0, R0, R0] [Mat t.width x.width] :=
  tensorMap [w, ε, _r, _s] =>
    letTensor c : ⟨.complex,[t.width,x.width]⟩ := JetSpline.coefficients t x w;
    letTensor margin : Mat t.width x.width := zeroMargin t x tCut xLo xHi c ε;
    yieldTensors [margin]

private def splineChecks (r : SplineLayout P) : Region (JetSpline.Data r.t r.x) [R0, R0, R0] :=
  (Region.mk [[r.t.cells], [r.x.cells]] (meshGaps r.t r.x)).inter
    ((Region.mk [[], [], [], [], [], [], []] (endpoints r.t r.x r.tCut r.xLo r.xHi)).inter
      (Region.mk [[r.t.width, r.x.width]] (zeroChecks r.t r.x r.tCut.val r.xLo.val r.xHi.val)))

private def splineArgs (s : Layout P) (r : SplineLayout P) :
    TensorMap [P, R0] [JetSpline.Data r.t r.x, R0, R0, R0] :=
  ((parent P).pipeMaps r.data).pairMaps ((slack P).pairMaps (radiusArgs s))

private def componentCheck (s : Layout P) (l : ℤ × ℤ) (a : Fin 3) : Region P [R0] :=
  let r := s.amp l a
  let check :=  splineChecks r
  ⟨check.shapes, (splineArgs s r).pipeMaps check.residuals⟩

private def checks (s : Layout P) : List (Region P [R0]) :=
  s.labels.flatMap (fun l => (List.finRange 3).map (componentCheck s l))

def certificate (s : Layout P) : Certificate P [R0] where
  premise := ⟨[[]], slack P⟩
  conclusion := (checks s).foldr Region.inter (radiusChecks s)

end AlpogeBuckmaster.Translation.PotentialCyl
