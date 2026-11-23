import Auxiliary.FarFieldValues
import Translation.ModeCover

namespace AlpogeBuckmaster.Translation.FarField

open NumericalCertificates ComplexNode Breakdown.CertCell TailBand
open private entryEnv from Translation.ModeCover
noncomputable section

/-- The mode cover can reuse the exterior chart bounds globally. Its three
additional entry penalties have their own evaluator and exact links. -/
def exteriorChargeProjection (s : Layout width n c e m) (w : Tensor (CVec width))
    (D : CellLayerData k C e m) (ec : EntryCharges)
    (entryMap : TensorMap [CVec width, R0, R0] [R0, R0, R0])
    (entry_eq : ∀ p, entryMap.eval (entryEnv w p) =
      ModeCover.scalarArgs [ec.curlCharge p, ec.gradCharge p, ec.velCharge p]) :
    ModeCover.ExteriorChargeProjection w ec ((withExteriorCharges s w D).charges none) where
  entryMap := entryMap
  entry_eq := entry_eq
  modeMap := exteriorChargesMap s
  mode_eq ι p := exteriorCharges_eval s w ι p

end
end AlpogeBuckmaster.Translation.FarField
