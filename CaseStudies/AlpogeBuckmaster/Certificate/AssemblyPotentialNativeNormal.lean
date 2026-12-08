import Certificate.AssemblyGammaNativeMoments
import Certificate.EntryChargeTableChecks

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open NumericalCertificates RealNode ComplexNode
open private physicalMoment from Certificate.EnergyLeafLowSlots
open private appendSlack from Certificate.EntryChargeTableChecks

abbrev C0 : TensorTy := ⟨.complex,[]⟩

abbrev PortColumns (n d : ℕ) : TensorTy := ⟨.complex,[n,d+1,d+1]⟩
abbrev Walls := [R0,R0,R0,R0]

/-- Pair one physical polynomial column with one projection monomial. -/
def normalEntry (n d : ℕ) (v : Fin n) (i j : ℕ) (radial : Bool) :
    TensorMap (PortColumns n d :: Walls) [C0] :=
  tensorMap [f,rl,rh,zl,zh] =>
    letTensor out : C0 := ∑ᵀ over [f[u,a,b] as c,rl,rh,zl,zh] =>
      c * Expr.toComplex
        (physicalMoment rl rh (a + .integer i + .integer (if radial then 1 else 0)) *
         physicalMoment zl zh (b + .integer j)) * δ[u,.integer v.val];
    yieldTensors [out]

def normalZero : TensorMap [C0,C0,R0] [R0] :=
  tensorMap [a,b,ε] =>
    letTensor residual : R0 := ∑ᵀ over [a,b,ε] => ε - ((a.re-b.re)^2 + (a.im-b.im)^2);
    yieldTensors [residual]

/-- The line weight times the radial factor of the field is always the
physical radial coordinate. The projection uses the line weight alone. -/
def normalRegion (field : TensorMap [P] [PortColumns n d])
    (projection : TensorMap [P] [PortColumns n e]) (walls : TensorMap [P] Walls)
    (v : Fin n) (i j : Fin (e+1)) (axis : Bool) : Region P [R0] :=
  let left := (field.pairMaps walls).pipeMaps (normalEntry n d v i.val j.val true)
  let right := (projection.pairMaps walls).pipeMaps (normalEntry n e v i.val j.val axis)
  ⟨[[]], (appendSlack (left.pairMaps right)).pipeMaps normalZero⟩

end AlpogeBuckmaster.Translation.AssemblyPotential
