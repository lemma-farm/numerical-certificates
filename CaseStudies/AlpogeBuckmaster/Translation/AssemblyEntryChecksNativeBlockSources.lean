import Translation.AssemblyEntryChecksNativeBlockMaps
import Translation.AssemblyCellCoverSources

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly AssemblyBlindness
open CellCalculusRecord (FiniteLayout)
open AssemblyCellBlocks AssemblyCellBlocks.Packed
noncomputable section

variable {shift : RowShift.Layout n} (l : FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    {p : CellPlan n} (v : p.Inputs P l.rowCount k)
local notation "L" => p.axes l w D same

/-- Use the same static width and row enumeration as the installed block decoder. -/
def packedBlockView : Values P (CVec (Packed.width L)) :=
  (p.width_axes l w D same).symm ▸ v.blocks

set_option maxHeartbeats 500000 in
theorem packedRowMapView_eval {T : TreeEntry (l.withCharges w D same) (l.decodeWithPins w D same)}
    (s : Seeds (l.withCharges w D same) (l.decodeWithPins w D same) T) (K : Fin D.mesh.count) :
    read (rowMapView L (packedBlockView l w D same v) K) w =
      rowMapTable (decodeEntries L (v.blockTables l w D same) s).assembly K ((L).var K) :=
  rowMapView_eval L _ (fun J => v.codes (J.cast (congrArg CellMesh.count same).symm)) s w K

end
end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
