import Translation.CellReductionBasis
import Translation.CellCalculusRecordPins

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates RealNode Breakdown.CertCell CellCalculus
open CellCalculusRecord (FiniteLayout)
open CellCalculusRecord.FiniteLayout (basisDegree)
noncomputable section
set_option maxRecDepth 2400
set_option maxHeartbeats 1200000

section
set_option hygiene false
variable {n width c e m extra : ℕ} {base : InstanceData.Reduction.Layout n width c e m}
local notation "P" => CellReduction.Data base extra
local notation "k" => InstanceData.Reduction.parameters base
local notation "S" => RowActuators.Layout.rowShift (InstanceData.Reduction.rowLayout base)

variable (l : FiniteLayout P S k) (domain : Region P [Vec k])
  (coef : CellReduction.CoefficientFields P S k) (charge : CellReduction.ChargeFields P)
  (radial height : (K : Fin n) → TensorMap [P] [EnergyLeaf.BasisCoefficients (basisDegree S K)])
  (v : (CellReduction.certificate base extra (CellReduction.reductionPrograms base extra l domain coef charge
    (CellReduction.canonicalBasisFields S radial height))).witness)

local notation "record" => l.forReduction base (CellReduction.reductionInput base extra)

variable (D : CellLayerData k (Fin c) e m) (same : (record).toLayout.mesh v.val = D.mesh)
local notation "R" => (record).decodeWithPins v.val D same

theorem energyTables_match_withPins (K : Fin D.mesh.count) :
    ((record).energyTables radial height v.val D same K).Matches R := by
  have h := CellReduction.energyTables_match_of_witness l domain coef charge radial height v D same K
  exact ⟨h.basis, h.degree, h.localMatrix⟩

end
end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
