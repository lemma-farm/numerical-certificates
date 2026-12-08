import Certificate.CoefficientCoverPrograms
import Certificate.ChargedCoverReplay
import Translation.ModeCoverCellCharges
import Translation.CellCalculusRecordReductionPreserve
import Translation.InstanceDataReductionNative

namespace AlpogeBuckmaster.Translation.ModeCoverNative

open NumericalCertificates RealNode ComplexNode InstanceData
open ModeCoverLabels CoefficientEnclosure
open WeightEnclosure (ChartBoundLayout)
open WeightEnclosure.Cumulative (Parameters)

abbrev Sources (s : Reduction.Layout n width c e m) (P : TensorTy) := Reduction.Native.Sources s P

/-- Use one coefficient layout and one table view for all cover rows. -/
structure ChecksLayout (s : Reduction.Layout n width c e m) (a : Sources s P)
    (cover : Layout e m) (tableWidth : ℕ) where
  tableData : TensorMap [P] [CVec tableWidth]
  table : CoverTableLayout tableWidth n cover
  cellShift : Fin n → cover.Bucket → ChartBoundLayout tableWidth
  exterior : ExteriorCoverData.ChargeLayout a.exteriorWidth

noncomputable section

variable {s : Reduction.Layout n width c e m} {a : Sources s P} {cover : Layout e m}

def packedPlane (u : TensorMap [P] [CVec width]) : TensorMap [P,R0,R0] [CVec width,R0,R0] :=
  let data : TensorMap [P,R0,R0] [P] := .ret (.cons .here .nil)
  (data.pipeMaps u).pairMaps (tensorMap [_w,r,z] => yieldTensors [r,z])

def ChecksLayout.coefficients
    (L : ChecksLayout s a cover tableWidth) (cls : cover.Bucket → Fin c) (row : CoverRow n cover) :
    TensorMap (ChargedCoverReplay.Inputs P (Parameters s)) ChargedCoverReplay.Coefficients :=
  (packedSetCoefficientMap s a.reduction L.tableData cover row.bucket (cls row.bucket)
    L.table.length (row.piece L.table)).pipeMaps withZeroCross

def ChecksLayout.guard (L : ChecksLayout s a cover tableWidth) (row : CoverRow n cover) :
    Region P FarField.PlaneTests :=
  coverSpatialGuard (a.reduction.pipeMaps (Reduction.wallInput s)) L.tableData L.table row

def ChecksLayout.radius (L : ChecksLayout s a cover tableWidth) (b : cover.Bucket) :=
  L.tableData.pipeMaps (ExteriorCoverData.readReal (L.table.far b).radius)

def ChecksLayout.rayBounds (L : ChecksLayout s a cover tableWidth) (b : cover.Bucket) :
    TensorMap [P] [R0,R0,R0] :=
  let f := L.table.far b
  let read := ExteriorCoverData.readReal (width := tableWidth)
  L.tableData.pipeMaps ((read f.gradient).pairMaps ((read f.velocity).pairMaps (read f.cross)))

def ChecksLayout.inverseSquare (L : ChecksLayout s a cover tableWidth) (b : cover.Bucket) :=
  L.tableData.pipeMaps (ExteriorCoverData.readReal (L.table.far b).inverseSquare)

def ChecksLayout.cellCharges (_L : ChecksLayout s a cover tableWidth) (K : Fin n) (b : cover.Bucket) :=
  ModeCoverCellCharges.chargeMap (a.cells.forReduction s a.reduction) K
    (ModeCoverCellCharges.bucketRow a.cells.chargeKey cover b)

def ChecksLayout.exteriorCharges (L : ChecksLayout s a cover tableWidth) :=
  (packedPlane a.exteriorData).pipeMaps (ExteriorCoverData.entryValues a.exterior L.exterior)

def ChecksLayout.cellShiftMap (L : ChecksLayout s a cover tableWidth) (K : Fin n) (b : cover.Bucket) :=
  (packedPlane L.tableData).pipeMaps (FarField.planeBound L.table.length (L.cellShift K b))

def ChecksLayout.compactShift (L : ChecksLayout s a cover tableWidth) (b : cover.Bucket) :=
  (packedPlane L.tableData).pipeMaps ((L.table.compact b).shiftMap L.table.length)

def ChecksLayout.cellCertificate
    (L : ChecksLayout s a cover tableWidth) (cls : cover.Bucket → Fin c) (K : Fin n) (b : cover.Bucket) :=
  ChargedCoverReplay.pointCertificate (ChargedCoverReplay.azimuthNat cover b)
    (L.guard (.cell K b)) (L.coefficients cls (.cell K b)) (L.cellCharges K b) (L.cellShiftMap K b)

def ChecksLayout.compactCertificate
    (L : ChecksLayout s a cover tableWidth) (cls : cover.Bucket → Fin c) (b : cover.Bucket) :=
  ChargedCoverReplay.pointCertificate (ChargedCoverReplay.azimuthNat cover b)
    (L.guard (.compact b)) (L.coefficients cls (.compact b)) L.exteriorCharges (L.compactShift b)

def ChecksLayout.rayCertificate
    (L : ChecksLayout s a cover tableWidth) (cls : cover.Bucket → Fin c) (b : cover.Bucket) :=
  ChargedCoverReplay.rayCertificate (ChargedCoverReplay.azimuthNat cover b)
    (L.guard (.far b)) (L.coefficients cls (.far b)) L.exteriorCharges (L.rayBounds b)

def ChecksLayout.budgetCertificate (L : ChecksLayout s a cover tableWidth) (b : cover.Bucket) :=
  ChargedCoverReplay.budgetCertificate (L.table.far b).shape (ChargedCoverReplay.azimuthNat cover b)
    (L.inverseSquare b) (L.rayBounds b)

def ChecksLayout.geometryCertificate (L : ChecksLayout s a cover tableWidth) (b : cover.Bucket) :=
  (L.table.far b).shape.geometryCertificate (a.reduction.pipeMaps (Reduction.wallInput s)) (L.radius b)

/-- The square branch has the weaker inverse-square constant for axial
buckets, so its static shape selector is checked in the certificate. -/
def ChecksLayout.squareCheck (L : ChecksLayout s a cover tableWidth) (b : cover.Bucket) :
    Region P T :=
  let valid := match (L.table.far b).shape with
    | .ray => true
    | .square => cover.isAxial b
  ⟨[[]], .bind (t := R0) (∑ᵀ over [] => if valid then 1 else 0) (.ret (.cons .here .nil))⟩

end
end AlpogeBuckmaster.Translation.ModeCoverNative
