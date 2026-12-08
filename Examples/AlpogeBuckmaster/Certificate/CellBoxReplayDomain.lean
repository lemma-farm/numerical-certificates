import Certificate.CellMesh

namespace AlpogeBuckmaster.Translation.CellBoxReplay

open NumericalCertificates

abbrev Inputs := [R0,R0,R0]

/-- The coordinate inputs are unrestricted because the cell map clamps them. -/
def premise : Region P Inputs :=
  ⟨[[]], tensorMap [_w,ε,_r,_z] => yieldTensors [ε]⟩

private def clamp (lo hi x : Expr V .real) : Expr V .real :=
  let t := (lo+x+|lo-x|)/2
  (hi+t-|hi-t|)/2

private def clampWithWalls (K : Fin n) : TensorMap [P,CellMesh.Data n,R0,R0] [P,R0,R0] :=
  tensorMap [w,table,r,z] =>
    letTensor loR : R0 := CellRows.endpoint table (CellMesh.wall K 0);
    letTensor hiR : R0 := CellRows.endpoint table (CellMesh.wall K 1);
    letTensor loZ : R0 := CellRows.endpoint table (CellMesh.wall K 2);
    letTensor hiZ : R0 := CellRows.endpoint table (CellMesh.wall K 3);
    letTensor radial : R0 := ∑ᵀ over [loR,hiR,r] => clamp loR hiR r;
    letTensor height : R0 := ∑ᵀ over [loZ,hiZ,z] => clamp loZ hiZ z;
    yieldTensors [w,radial,height]

def clampPoint (walls : TensorMap [P] [CellMesh.Data n]) (K : Fin n) :
    TensorMap (P :: Inputs) [P,R0,R0] :=
  let parent : TensorMap (P :: Inputs) [P] := tensorMap [w,_ε,_r,_z] => yieldTensors [w]
  let seeds : TensorMap (P :: Inputs) [R0,R0] := tensorMap [_w,_ε,r,z] => yieldTensors [r,z]
  (parent.pairMaps ((parent.pipeMaps walls).pairMaps seeds)).pipeMaps (clampWithWalls K)

end AlpogeBuckmaster.Translation.CellBoxReplay
