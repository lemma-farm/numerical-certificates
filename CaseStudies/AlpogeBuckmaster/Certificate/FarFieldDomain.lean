import Certificate.CellCover

namespace AlpogeBuckmaster.Translation.FarField

open NumericalCertificates RealNode

abbrev PlaneTests := [R0, R0, R0]

def negateClearance : TensorMap [R0] [R0] :=
  tensorMap [b] =>
    letTensor gap : R0 := ∑ᵀ over [b] => -b;
    yieldTensors [gap]

/-- Admit positive slack and points in the open half-plane outside every
closed cell. A point on any cell edge belongs to that cell. -/
def exteriorDomain (n : ℕ) : Region (CellMesh.Data n) PlaneTests :=
  let point : TensorMap (CellMesh.Data n :: PlaneTests) (CellCover.Point n) :=
    tensorMap [w, _ε, r, z] => yieldTensors [w, r, z]
  let tests : TensorMap (CellMesh.Data n :: PlaneTests) [R0, R0, R0] :=
    tensorMap [_w, ε, r, z] => yieldTensors [ε, r, z]
  let outside : TensorMap (CellMesh.Data n :: PlaneTests) [R0] :=
    (point.pipeMaps (CellCover.bestClearance (List.finRange n))).pipeMaps negateClearance
  ⟨[[], [], [], []], tests.pairMaps outside⟩

/-- Cartesian components of the paper's cylindrical point (r, θ, z). -/
def cylindricalPoint : TensorMap [R0, R0, R0] [Vec 3] :=
  tensorMap [r, z, θ] =>
    letTensor y : Vec 3 := ∑ᵀ (i) over [r, z, θ] =>
      δ[i, 0] * r * Expr.cos θ + δ[i, 1] * r * Expr.sin θ + δ[i, 2] * z;
    yieldTensors [y]

end AlpogeBuckmaster.Translation.FarField
