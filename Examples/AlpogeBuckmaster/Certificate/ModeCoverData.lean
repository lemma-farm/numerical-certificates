import Batteries.Tactic.OpenPrivate
import Certificate.ModeCoverGeometry
import Certificate.FarFieldDomain
import Certificate.JetSelected

namespace AlpogeBuckmaster.Translation.ModeCoverData

open NumericalCertificates RealNode
open FarField (PlaneTests)
open ModeCover (Shape)
open private maxR from Certificate.CellCover

private def keep (P : TensorTy) : TensorMap (P :: PlaneTests) [P] := .ret (.cons .here .nil)

private def coordinates (P : TensorTy) : TensorMap (P :: PlaneTests) [R0,R0] :=
  tensorMap [_w,_ε,r,z] => yieldTensors [r,z]

def positivePlane (P : TensorTy) : Region P PlaneTests :=
  ⟨[[],[],[]],tensorMap [_w,ε,r,z] => yieldTensors [ε,r,z]⟩

def exteriorRegion (walls : TensorMap [P] [CellMesh.Data n]) : Region P PlaneTests :=
  let query : TensorMap (P :: PlaneTests) PlaneTests :=
    tensorMap [_w,ε,r,z] => yieldTensors [ε,r,z]
  ⟨(FarField.exteriorDomain n).shapes,
    (((keep P).pipeMaps walls).pairMaps query).pipeMaps (FarField.exteriorDomain n).residuals⟩

private def weakSide (negative : Bool) : TensorMap [R0] [R0] :=
  tensorMap [x] =>
    letTensor flag : R0 := ∑ᵀ over [x] => JetSpline.nonnegativeSide (if negative then -x else x);
    yieldTensors [flag]

private def cutoffEvaluator : ModeCover.Shape → TensorMap [R0,R0,R0] [R0]
  | .ray => tensorMap [R,r,z] =>
    letTensor gap : R0 := ∑ᵀ over [R,r,z] => Expr.sqrt (r^2+z^2)-R;
    yieldTensors [gap]
  | .square => tensorMap [R,r,z] =>
    letTensor gap : R0 := ∑ᵀ over [R,r,z] => maxR r z-R;
    yieldTensors [gap]

def cutoffMargin (shape : ModeCover.Shape) (radius : TensorMap [P] [R0]) :
    TensorMap (P :: PlaneTests) [R0] :=
  (((keep P).pipeMaps radius).pairMaps (coordinates P)).pipeMaps (cutoffEvaluator shape)

/-- The unbounded part uses strict cutoff comparison. -/
def rayDomain (shape : ModeCover.Shape) (radius : TensorMap [P] [R0]) : Region P PlaneTests :=
  (positivePlane P).inter ⟨[[]],cutoffMargin shape radius⟩

/-- The bounded part contains the cutoff boundary and excludes all closed cells. -/
def compactDomain (shape : ModeCover.Shape) (walls : TensorMap [P] [CellMesh.Data n])
    (radius : TensorMap [P] [R0]) : Region P PlaneTests :=
  (exteriorRegion walls).inter ⟨[[]],(cutoffMargin shape radius).pipeMaps (weakSide true)⟩

/-- Off-mode clauses include a cell wall whenever it lies in the open half-plane. -/
def cellDomain (walls : TensorMap [P] [CellMesh.Data n]) (K : Fin n) : Region P PlaneTests :=
  let point := ((keep P).pipeMaps walls).pairMaps (coordinates P)
  (positivePlane P).inter ⟨[[]],(point.pipeMaps (CellCover.cellClearance K)).pipeMaps (weakSide false)⟩

/-- Add a seed without changing the spatial guard. The coefficient programs
project this input to an admissible parameter before evaluation. -/
def withSeed (k : ℕ) (g : Region P PlaneTests) : Region P (Vec k :: PlaneTests) :=
  let drop : TensorMap (P :: Vec k :: PlaneTests) (P :: PlaneTests) :=
    tensorMap [w,_q,ε,r,z] => yieldTensors [w,ε,r,z]
  ⟨g.shapes,drop.pipeMaps g.residuals⟩

end AlpogeBuckmaster.Translation.ModeCoverData
