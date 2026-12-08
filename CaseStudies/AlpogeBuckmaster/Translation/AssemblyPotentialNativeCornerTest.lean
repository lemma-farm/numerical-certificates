import Certificate.EntryChargeTableChecks
import Translation.CellReductionCreditScalar

namespace AlpogeBuckmaster.Translation.AssemblyPotential

open NumericalCertificates RealNode
open CellReductionCredit (ScalarMap weak)
open private cornerScalar from Certificate.EntryChargeTableChecks
noncomputable section

def chargeCornerMap (corners : TensorMap [P] [EntryChargeData.CornerTable rows])
    (row : Fin rows) (field : Fin 3) (corner : Fin 4) : ScalarMap P :=
  corners.pipeMaps (tensorMap [c] =>
    letTensor value : R0 := cornerScalar c row (field.natAdd 4) corner;
    yieldTensors [value])

/-- Every branch compares one compiled demand to one original entry-charge
corner. The common denominator and credit caps are evaluated inside the views. -/
def cornerBudgetRegion (corners : TensorMap [P] [EntryChargeData.CornerTable rows])
    (row : Fin rows) (field : Fin 3) (corner : Fin 4) (demand : ScalarMap P) : Region P [R0] :=
  weak demand (chargeCornerMap corners row field corner)

end
end AlpogeBuckmaster.Translation.AssemblyPotential
