import Certificate.AssemblyGammaNativeTail
import Certificate.TreeGaugeKernel
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.AssemblyRows.ProjectionProgram
open NumericalCertificates RealNode AssemblyGamma
open ComplexNode (CMat)
open private physicalMoment from Certificate.EnergyLeafLowSlots

abbrev Walls := [R0, R0, R0, R0]
abbrev powerCount (d : ℕ) := (d + 1) * (d + 1)

/-- Integrate each pair of physical monomials against the selected cell metric. -/
def gram (d : ℕ) (axis : Bool) : TensorMap Walls [CMat (powerCount d) (powerCount d)] :=
  tensorMap [rlo,rhi,zlo,zhi] =>
    letTensor H : CMat (powerCount d) (powerCount d) :=
      ∑ᵀ (i,j) over [rlo,rhi,zlo,zhi] =>
        let stride := Expr.integer (d + 1)
        Expr.toComplex (physicalMoment rlo rhi
          (i / stride + j / stride + .integer (if axis then 1 else 0)) *
          physicalMoment zlo zhi (i % stride + j % stride));
    yieldTensors [H]

private def flatten (d : ℕ) : TensorMap [PolyColumns 1 1 d] [CMat (powerCount d) 1] :=
  tensorMap [x] =>
    letTensor v : CMat (powerCount d) 1 :=
      ∑ᵀ (i,l) over [x[s,k,a,b]] => δ[i,b + .integer (d+1) * a] * x;
    yieldTensors [v]

/-- Compute the normal moments of the weighted physical source minus the
low polynomial, then flatten the two exponent axes in row-major order. -/
def normalMap {P : TensorTy} {d e : ℕ}
    (source : TensorMap [P] [PolyColumns 1 1 d]) (low : TensorMap [P] [PolyColumns 1 1 e])
    (walls : TensorMap [P] Walls) (axis : Bool) : TensorMap [P] [CMat (powerCount e) 1] :=
  let tail := (source.pairMaps low).pipeMaps (tailColumns 1 1 d e false)
  ((tail.pairMaps walls).pipeMaps (normalMoments 1 1 (max (d+1) e) e axis)).pipeMaps (flatten e)

private def subtractIdentity (n : ℕ) : TensorMap [CMat n n] [CMat n n] :=
  tensorMap [x] =>
    letTensor r : CMat n n := ∑ᵀ (i,j) over [x[i,j]] => x - δ[i,j];
    yieldTensors [r]

/-- Compare the proposed left inverse against the Gram of these same walls. -/
def inverseMap {P : TensorTy} {d : ℕ}
    (inverse : TensorMap [P] [CMat (powerCount d) (powerCount d)]) (walls : TensorMap [P] Walls)
    (axis : Bool) : TensorMap [P] [CMat (powerCount d) (powerCount d)] :=
  ((inverse.pairMaps (walls.pipeMaps (gram d axis))).pipeMaps
    (TreeGauge.complexProduct (powerCount d) (powerCount d) (powerCount d))).pipeMaps
      (subtractIdentity (powerCount d))

end AlpogeBuckmaster.Translation.AssemblyRows.ProjectionProgram
