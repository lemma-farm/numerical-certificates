import Certificate.CellMesh

namespace AlpogeBuckmaster.Translation.ModeCover

open NumericalCertificates

/-- The unbounded patch uses a constant radial cutoff or a square cutoff. -/
inductive Shape where
  | ray
  | square
  deriving DecidableEq

namespace Shape

private def packedArgs (walls : TensorMap [P] [CellMesh.Data n]) (radius : TensorMap [P] [R0]) :
    TensorMap [P,R0] [CellMesh.Data n,R0,R0] :=
  let witness : TensorMap [P,R0] [P] := tensorMap [w,_ε] => yieldTensors [w]
  let slack : TensorMap [P,R0] [R0] := tensorMap [_w,ε] => yieldTensors [ε]
  (witness.pipeMaps (walls.pairMaps radius)).pairMaps slack

def radiusCheck : Region (CellMesh.Data n) [R0,R0] :=
  ⟨[[]], tensorMap [_walls,R,_ε] => yieldTensors [R]⟩

/-- Weak endpoint checks put every open-quadrant point of the cell in
the bounded complement of the chosen exterior patch. -/
def cellCheck (s : Shape) (i : Fin n) : Region (CellMesh.Data n) [R0,R0] :=
  match s with
  | .ray =>
    ⟨[[]], tensorMap [walls,R,ε] =>
      letTensor r : R0 := CellRows.endpoint walls (CellMesh.wall i 1);
      letTensor z : R0 := CellRows.endpoint walls (CellMesh.wall i 3);
      letTensor gap : R0 := ∑ᵀ over [R,r,z,ε] => R^2-(r^2+z^2)+ε;
      yieldTensors [gap]⟩
  | .square =>
    ⟨[[],[]], tensorMap [walls,R,ε] =>
      letTensor r : R0 := CellRows.endpoint walls (CellMesh.wall i 1);
      letTensor z : R0 := CellRows.endpoint walls (CellMesh.wall i 3);
      letTensor radial : R0 := ∑ᵀ over [R,r,ε] => R-r+ε;
      letTensor height : R0 := ∑ᵀ over [R,z,ε] => R-z+ε;
      yieldTensors [radial,height]⟩

private def pull (args : TensorMap [P,R0] [CellMesh.Data n,R0,R0])
    (r : Region (CellMesh.Data n) [R0,R0]) : Region P [R0] :=
  ⟨r.shapes, args.pipeMaps r.residuals⟩

/-- The wall and radius views read the same parent witness as the rest of
the cover. The final region has one finite endpoint check per mesh cell. -/
def geometryCertificate (s : Shape) (walls : TensorMap [P] [CellMesh.Data n])
    (radius : TensorMap [P] [R0]) : Certificate P [R0] where
  premise := ⟨[[]], tensorMap [_w,ε] => yieldTensors [ε]⟩
  conclusion :=
    let args := packedArgs walls radius
    (List.finRange n).foldr (fun i rest => (pull args (cellCheck s i)).inter rest)
      (pull args radiusCheck)

end Shape
end AlpogeBuckmaster.Translation.ModeCover
