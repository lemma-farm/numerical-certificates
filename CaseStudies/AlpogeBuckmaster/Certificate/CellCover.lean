import Certificate.CellMesh

namespace AlpogeBuckmaster.Translation.CellCover
open NumericalCertificates
open TensorMap (pipeMaps pairMaps)

private def maxR (a b : Expr V .real) := (a+b+|a-b|)/2
private def minR (a b : Expr V .real) := (a+b-|a-b|)/2

abbrev Tests := [R0,R0,R0,R0]

abbrev Point (n : ℕ) := [CellMesh.Data n,R0,R0]

def cellClearance (i : Fin n) : TensorMap (Point n) [R0] :=
  tensorMap [w,r,z] =>
    letTensor lo : R0 := CellRows.endpoint w (CellMesh.wall i 0);
    letTensor hi : R0 := CellRows.endpoint w (CellMesh.wall i 1);
    letTensor bottom : R0 := CellRows.endpoint w (CellMesh.wall i 2);
    letTensor top : R0 := CellRows.endpoint w (CellMesh.wall i 3);
    letTensor gap : R0 := ∑ᵀ over [lo,hi,bottom,top,r,z] =>
      minR (minR (r-lo) (hi-r)) (minR (z-bottom) (top-z));
    yieldTensors [gap]

/-- A negative initial value makes a point uncovered when the list is empty. -/
def bestClearance : List (Fin n) → TensorMap (Point n) [R0]
  | [] => tensorMap [_w,_r,_z] =>
      letTensor absent : R0 := ∑ᵀ over [] => -1;
      yieldTensors [absent]
  | i :: is => pipeMaps (pairMaps (cellClearance i) (bestClearance is))
      (tensorMap [a,b] =>
        letTensor best : R0 := ∑ᵀ over [a,b] => maxR a b;
        yieldTensors [best])

def pointArgs (n : ℕ) : TensorMap (CellMesh.Data n :: Tests) (Point n) :=
  tensorMap [w,_ε,_H,r,z] => yieldTensors [w,r,z]

def squareExclusion (n : ℕ) : TensorMap (CellMesh.Data n :: Tests) [R0,R0] :=
  tensorMap [_w,ε,H,r,z] =>
    letTensor outside : R0 := ∑ᵀ over [H,r,z] =>
      maxR (maxR (-r) (r-H)) (maxR (-z) (z-H));
    yieldTensors [outside,ε]

def marginCheck : TensorMap [R0,R0,R0] [R0] :=
  tensorMap [best,outside,ε] =>
    letTensor margin : R0 := ∑ᵀ over [best,outside,ε] => maxR outside (best+ε);
    yieldTensors [margin]

/-- Tests are positive slack, the common radius, and the two point coordinates.
A point must be outside the closed square or pass the relaxed cell clearance check. -/
def checks (n : ℕ) : Region (CellMesh.Data n) Tests :=
  ⟨[[]], pipeMaps
    (pairMaps (pipeMaps (pointArgs n) (bestClearance (List.finRange n))) (squareExclusion n))
    marginCheck⟩

end AlpogeBuckmaster.Translation.CellCover
