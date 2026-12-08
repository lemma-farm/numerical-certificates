import Translation.CellReductionRecord
import Translation.CellLeafBasisCandidate

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates Breakdown.CertCell Breakdown.CertCell.CellCalculus EnergyLeaf
open CellCalculusRecord.FiniteLayout (basisDegree)
open private reductionRowWitness_val from Translation.CellCalculusRecordReduction
noncomputable section

def canonicalBasisFields (s : RowShift.Layout n)
    (radial height : (K : Fin n) → TensorMap [P] [BasisCoefficients (basisDegree s K)]) : BasisFields P n :=
  ⟨basisDegree s, radial, height⟩

variable {n width c e m extra : ℕ} {s : InstanceData.Reduction.Layout n width c e m}
local notation "S" => RowActuators.Layout.rowShift (InstanceData.Reduction.rowLayout s)
local notation "k" => InstanceData.Reduction.parameters s
local notation "P" => Data s extra

set_option maxRecDepth 2400 in
theorem reductionRowWitness_eq {a : Programs P n k} (w : (certificate s extra a).witness) :
    (CellCalculusRecord.reductionRowWitness s (reductionWitness w)).val = read (rowInput s extra) w.val :=
  (reductionRowWitness_val s (reductionWitness w)).trans <|
    (CellCalculusRecord.reductionRowView_eval s (reductionWitness w).val).symm.trans (rowInput_eval w).symm

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1000000 in
/-- The energy forms of the decoded cell record use the checked bases and
matrix coefficients from the joint witness. -/
theorem energyTables_match_of_witness
    (l : CellCalculusRecord.FiniteLayout P S k) (domain : Region P [RealNode.Vec k])
    (coef : CoefficientFields P S k) (charge : ChargeFields P)
    (radial height : (K : Fin n) → TensorMap [P] [BasisCoefficients (basisDegree S K)])
    (w : (certificate s extra (reductionPrograms s extra l domain coef charge
      (canonicalBasisFields S radial height))).witness)
    (D : CellLayerData k (Fin c) e m)
    (same : (l.forReduction s (reductionInput s extra)).toLayout.mesh w.val = D.mesh)
    (K : Fin D.mesh.count) :
    let decoded := l.forReduction s (reductionInput s extra)
    (decoded.energyTables radial height w.val D same K).Matches (decoded.decode w.val D same) := by
  intro decoded
  let row := CellCalculusRecord.reductionRowWitness s (reductionWitness w)
  have eq : row.val = decoded.toLayout.rowData w.val := reductionRowWitness_eq w
  exact decoded.energyTables_match_of_pass radial height w.val D same
    (checked_of_witness w).basis row eq K

end
end AlpogeBuckmaster.Translation.CellReduction
