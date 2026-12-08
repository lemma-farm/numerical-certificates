import Translation.PairSurrogatePacked
import Translation.PairSurrogatePackedReduction
import Translation.ReductionNumbers

namespace AlpogeBuckmaster.Translation.PairSurrogate.Native

open NumericalCertificates RealNode
open Breakdown.CertCell Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation
noncomputable section

abbrev onReduction (r : ReductionLayout n width c e m)
    (v : InstanceData.Reduction.Native.Sources r P)
    {l : CellCalculusRecord.FiniteLayout P (InstanceData.Reduction.rowLayout r).rowShift
      (InstanceData.Reduction.parameters r)} (a : PackedLayout l) : PackedLayout l :=
  { a with actuators := reductionActuators r v }

end
end AlpogeBuckmaster.Translation.PairSurrogate.Native
