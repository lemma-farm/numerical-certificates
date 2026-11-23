import Translation.CoefficientCoverTables
import Translation.ModeCoverCellCharges

namespace AlpogeBuckmaster.Translation.ModeCoverNative

open NumericalCertificates ComplexNode
open Breakdown.CertCell Breakdown.CertCell.TailBand Breakdown.CellCert.GivenFields
open ModeCover ModeCoverLabels CoefficientEnclosure
open CellCalculusRecord (FiniteLayout)
open WeightEnclosure (ChartBoundLayout)
noncomputable section

variable {t : RowShift.Layout n}

def cellEntry (D : CellLayerData k C e m) (cover : Layout e m)
    (table : CoverTableLayout tableWidth n cover)
    (cellShift : Fin n → cover.Bucket → ChartBoundLayout tableWidth)
    (cells : FiniteLayout P t k) (chart : ChartParams) (packedTable : Tensor (CVec tableWidth))
    (count : D.mesh.count = n) (w : Tensor P) (K : Fin D.mesh.count) (b : cover.Bucket) :
    PointEntry e m :=
  let K' := K.cast count
  let d := cells.charges w
  { pieces := (table.cell K' b).decode packedTable chart
    charges := ModeCoverCellCharges.entryCharges d K' (D.mesh.box K) (ModeCoverCellCharges.bucketRow d.keys cover b)
    shift := planeBoundValue chart (cellShift K' b) packedTable }

def decodeOff (D : CellLayerData k C e m) (cover : Layout e m) (cls : cover.Bucket → C)
    (table : CoverTableLayout tableWidth n cover)
    (cellShift : Fin n → cover.Bucket → ChartBoundLayout tableWidth)
    (cells : FiniteLayout P t k) (chart : ChartParams) (packedTable : Tensor (CVec tableWidth))
    (count : D.mesh.count = n) (w : Tensor P) : Assembly.OffModeCover D :=
  offCover D cover cls (cellEntry D cover table cellShift cells chart packedTable count w)

def decodeExterior (D : CellLayerData k C e m) (cover : Layout e m) (cls : cover.Bucket → C)
    (table : CoverTableLayout tableWidth n cover)
    (chart : ChartParams) (packedTable : Tensor (CVec tableWidth)) (ec : EntryCharges) :
    Assembly.ExteriorCover C e m :=
  exteriorCover D cover cls (fun b => (table.far b).decode packedTable chart)
    (fun b => (table.compact b).decode packedTable chart) ec

end
end AlpogeBuckmaster.Translation.ModeCoverNative
