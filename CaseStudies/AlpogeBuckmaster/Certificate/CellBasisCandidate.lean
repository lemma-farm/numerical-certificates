import Certificate.CellBasis
import Certificate.CellMesh

namespace AlpogeBuckmaster.Translation.CellBasisCandidate
open NumericalCertificates RealNode EnergyLeaf

/-- Both basis matrices project from the common candidate. The wall view
and axis metadata are those of the row mesh. -/
structure Layout (P : TensorTy) (n : ℕ) where
  mesh : CellMesh.Layout n
  walls : TensorMap [P] [CellMesh.Data n]
  degree : Fin n → ℕ
  radial : (K : Fin n) → TensorMap [P] [BasisCoefficients (degree K)]
  height : (K : Fin n) → TensorMap [P] [BasisCoefficients (degree K)]

def axisTable (l : Layout P n) (K : Fin n) (radial : Bool) :
    TensorMap [P] [BasisCoefficients (l.degree K)] :=
  if radial then l.radial K else l.height K

def shift (l : Layout P n) (K : Fin n) (radial : Bool) : ℕ :=
  if radial && (l.mesh.cells K).axis then 1 else 0

def lower (radial : Bool) : Fin 4 := if radial then 0 else 2

def upper (radial : Bool) : Fin 4 := if radial then 1 else 3

def endpoints (K : Fin n) (radial : Bool) : TensorMap [CellMesh.Data n] [R0,R0] :=
  tensorMap [w] =>
    letTensor lo : R0 := CellRows.endpoint w (CellMesh.wall K (lower radial));
    letTensor hi : R0 := CellRows.endpoint w (CellMesh.wall K (upper radial));
    yieldTensors [lo,hi]

def axisArgs (l : Layout P n) (K : Fin n) (radial : Bool) :
    TensorMap [P,R0] (CellBasis.Args (l.degree K)) :=
  let data : TensorMap [P,R0] [P] := tensorMap [w,_ε] => yieldTensors [w]
  let slack : TensorMap [P,R0] [R0] := tensorMap [_w,ε] => yieldTensors [ε]
  ((data.pipeMaps (axisTable l K radial)).pairMaps
    (data.pipeMaps (l.walls.pipeMaps (endpoints K radial)))).pairMaps slack

def liftCheck (l : Layout P n) (K : Fin n) (radial : Bool)
    (check : Region (BasisCoefficients (l.degree K)) [R0,R0,R0]) : Region P [R0] :=
  ⟨check.shapes, (axisArgs l K radial).pipeMaps check.residuals⟩

def axisChecks (l : Layout P n) (K : Fin n) (radial : Bool) : List (Region P [R0]) :=
  (CellBasis.checks (l.degree K) (shift l K radial)).map (liftCheck l K radial)

def checks (l : Layout P n) : List (Region P [R0]) :=
  (List.finRange n).flatMap (fun K => axisChecks l K true ++ axisChecks l K false)

/-- Check every finite basis against the actual walls, with a single slack
input shared by all cells and both directions. -/
def certificate (l : Layout P n) : Certificate P [R0] where
  premise := ⟨[[]], tensorMap [_w,ε] => yieldTensors [ε]⟩
  conclusion := (checks l).foldr Region.inter ⟨[],.ret .nil⟩

end AlpogeBuckmaster.Translation.CellBasisCandidate
