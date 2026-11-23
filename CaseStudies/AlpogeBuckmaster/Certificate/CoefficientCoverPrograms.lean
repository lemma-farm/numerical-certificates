import Certificate.CoefficientEnclosurePrograms
import Certificate.CoefficientEnclosureChecks
import Certificate.CoefficientCoverTables
import Certificate.ModeCoverData
import Certificate.InstanceDataReductionEval

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure
open NumericalCertificates RealNode ComplexNode InstanceData
open WeightEnclosure.Cumulative ModeCoverLabels
open private keep coordinates weakSide from Certificate.ModeCoverData

set_option maxHeartbeats 1200000

abbrev CoverInputs (P : TensorTy) (k : ℕ) := P :: CoefficientTests k

def coefficientParent (s : Reduction.Layout n width c e m)
    (project : TensorMap [P] [Reduction.Data s]) :
    TensorMap (CoverInputs P (Parameters s)) (CoefficientArgs s) :=
  let take : TensorMap (CoverInputs P (Parameters s)) [P] := .ret (.cons .here .nil)
  (take.pipeMaps project).pairMaps
    (tensorMap [_w,seed,ε,r,z] => yieldTensors [seed,ε,r,z])

def tablePoint (k : ℕ) (project : TensorMap [P] [CVec width]) :
    TensorMap (CoverInputs P k) (CoverPoint width) :=
  let take : TensorMap (CoverInputs P k) [P] := .ret (.cons .here .nil)
  (take.pipeMaps project).pairMaps
    (tensorMap [_w,_seed,_ε,r,z] => yieldTensors [r,z])

def packedSetCoefficientMap (s : Reduction.Layout n width c e m)
    (project : TensorMap [P] [Reduction.Data s]) (tables : TensorMap [P] [CVec tableWidth])
    (layout : ModeCoverLabels.Layout e m) (b : layout.Bucket) (cls : Fin c)
    (length : Fin tableWidth) (piece : PieceLayout tableWidth e m) :
    TensorMap (CoverInputs P (Parameters s)) CoefficientOutputs :=
  let point := tablePoint (Parameters s) tables
  packedCoefficientMap s (coefficientParent s project) cls
    (fun i => point.pipeMaps (piece.epsSetMap length layout b i))
    (fun i => point.pipeMaps (piece.muSetMap length layout b i))

/-- A point coefficient has zero cross term before its off-mode charges. -/
def withZeroCross : TensorMap CoefficientOutputs (CoefficientOutputs ++ [R0]) :=
  tensorMap [h,cg,c,g,v] =>
    letTensor zero : R0 := ∑ᵀ over [] => 0;
    yieldTensors [h,cg,c,g,v,zero]

inductive CoverRow (n : ℕ) {e m : ℕ} (layout : ModeCoverLabels.Layout e m)
  | cell (K : Fin n) (bucket : layout.Bucket)
  | far (bucket : layout.Bucket)
  | compact (bucket : layout.Bucket)

def CoverRow.bucket : CoverRow n layout → layout.Bucket
  | .cell _ b | .far b | .compact b => b

def CoverRow.piece {layout : ModeCoverLabels.Layout e m} (a : CoverTableLayout width n layout) :
    CoverRow n layout → PieceLayout width e m
  | .cell K b => a.cell K b
  | .far b => (a.far b).pieces
  | .compact b => (a.compact b).pieces

def coverSpatialGuard (walls : TensorMap [P] [CellMesh.Data n])
    (tables : TensorMap [P] [CVec width]) (a : CoverTableLayout width n layout)
    (row : CoverRow n layout) : Region P FarField.PlaneTests :=
  let radius (b : layout.Bucket) := tables.pipeMaps
    (ExteriorCoverData.readReal (a.far b).radius)
  match row with
  | .cell K _ => ModeCoverData.cellDomain walls K
  | .far b => ModeCoverData.rayDomain (a.far b).shape (radius b)
  | .compact b => ModeCoverData.compactDomain (a.far b).shape walls (radius b)

/-- Resolved tests include every point of the closed rectangle, including
axis points and boundary segments. -/
def resolvedSpatialGuard (walls : TensorMap [P] [CellMesh.Data n]) (K : Fin n) :
    Region P FarField.PlaneTests :=
  let point := ((keep P).pipeMaps walls).pairMaps (coordinates P)
  let slack : TensorMap (P :: FarField.PlaneTests) [R0] :=
    tensorMap [_w,ε,_r,_z] => yieldTensors [ε]
  ⟨[[],[]],slack.pairMaps (point.pipeMaps ((CellCover.cellClearance K).pipeMaps (weakSide false)))⟩

abbrev FloorInput := List.replicate 9 R0
abbrev ResolvedInput := List.replicate 11 R0

def coverFloorValues (k : ℕ) (floor : TensorMap [P] [R0])
    (sample : TensorMap (CoverInputs P k) CoefficientOutputs) :
    TensorMap (CoverInputs P k) FloorInput :=
  let take : TensorMap (CoverInputs P k) [P] := .ret (.cons .here .nil)
  let point : TensorMap (CoverInputs P k) [R0,R0,R0] :=
    tensorMap [_w,_seed,ε,r,z] => yieldTensors [r,z,ε]
  (take.pipeMaps floor).pairMaps (sample.pairMaps point)

def coverResolvedValues (k : ℕ) (lower : TensorMap [P] CoefficientOutputs)
    (sample : TensorMap (CoverInputs P k) CoefficientOutputs) :
    TensorMap (CoverInputs P k) ResolvedInput :=
  let take : TensorMap (CoverInputs P k) [P] := .ret (.cons .here .nil)
  let slack : TensorMap (CoverInputs P k) [R0] :=
    tensorMap [_w,_seed,ε,_r,_z] => yieldTensors [ε]
  (take.pipeMaps lower).pairMaps (sample.pairMaps slack)

def coverFloorCertificate {layout : ModeCoverLabels.Layout e m} (s : Reduction.Layout n width c e m)
    (project : TensorMap [P] [Reduction.Data s]) (tables : TensorMap [P] [CVec tableWidth])
    (a : CoverTableLayout tableWidth n layout) (cls : layout.Bucket → Fin c)
    (row : CoverRow n layout) : Certificate P (CoefficientTests (Parameters s)) :=
  let walls := project.pipeMaps (Reduction.wallInput s)
  let guard := ModeCoverData.withSeed (Parameters s) (coverSpatialGuard walls tables a row)
  let value := packedSetCoefficientMap s project tables layout row.bucket (cls row.bucket)
    a.length (row.piece a)
  ModeCover.checked (shapes := [[],[],[],[],[]]) guard (coverFloorValues _ (tables.pipeMaps a.floorMap) value) floorTest

def coverResolvedCertificate (s : Reduction.Layout n width c e m)
    (project : TensorMap [P] [Reduction.Data s]) (tables : TensorMap [P] [CVec tableWidth])
    (a : CoverTableLayout tableWidth n layout) (K : Fin n) (ι : Label) :
    Certificate P (CoefficientTests (Parameters s)) :=
  let walls := project.pipeMaps (Reduction.wallInput s)
  let guard := ModeCoverData.withSeed (Parameters s) (resolvedSpatialGuard walls K)
  let value := (coefficientParent s project).pipeMaps (packedResolvedCoefficientMap s ι)
  ModeCover.checked (shapes := [[],[],[],[],[]]) guard
    (coverResolvedValues _ (tables.pipeMaps (a.resolvedMap K ι)) value) resolvedTest

def coverResolvedFloorCertificate (s : Reduction.Layout n width c e m)
    (project : TensorMap [P] [Reduction.Data s]) (tables : TensorMap [P] [CVec tableWidth])
    (a : CoverTableLayout tableWidth n layout) (K : Fin n) (ι : Label) :
    Certificate P (CoefficientTests (Parameters s)) :=
  let walls := project.pipeMaps (Reduction.wallInput s)
  let guard := ModeCoverData.withSeed (Parameters s) (resolvedSpatialGuard walls K)
  let take : TensorMap (CoverInputs P (Parameters s)) [P] := .ret (.cons .here .nil)
  let value := (take.pipeMaps tables).pipeMaps (a.resolvedMap K ι)
  ModeCover.checked (shapes := [[],[],[],[],[]]) guard (coverFloorValues _ (tables.pipeMaps a.resolvedFloorMap) value) floorTest

def coverCertificatePass (C : Certificate P T) (w : Tensor P) : Prop :=
  IncludedAt w C.premise C.conclusion

/-- The finite three families test the same packed candidate. Resolved labels
use the static rows supplied for each cell by the model layout. -/
structure CoverPass {layout : ModeCoverLabels.Layout e m} (s : Reduction.Layout n width c e m)
    (project : TensorMap [P] [Reduction.Data s]) (tables : TensorMap [P] [CVec tableWidth])
    (a : CoverTableLayout tableWidth n layout) (cls : layout.Bucket → Fin c)
    (labels : Fin n → Finset Label) (w : Tensor P) : Prop where
  floor : ∀ row : CoverRow n layout, coverCertificatePass
    (coverFloorCertificate s project tables a cls row) w
  resolved : ∀ (K : Fin n) (ι : Label), ι ∈ labels K → coverCertificatePass
    (coverResolvedCertificate s project tables a K ι) w
  resolvedFloor : ∀ (K : Fin n) (ι : Label), ι ∈ labels K → coverCertificatePass
    (coverResolvedFloorCertificate s project tables a K ι) w

end AlpogeBuckmaster.Translation.CoefficientEnclosure
