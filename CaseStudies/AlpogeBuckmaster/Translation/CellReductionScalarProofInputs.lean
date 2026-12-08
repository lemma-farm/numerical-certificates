import Translation.CellReductionScalarChecks
import Translation.ReductionDefectRowsPacked

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates RealNode Breakdown Breakdown.CertCell
open Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation
open InstanceData.Reduction (Layout parameters)
open InstanceData.Reduction.Native (Sources)
noncomputable section
set_option hygiene false
set_option maxHeartbeats 650000
attribute [local irreducible] withScalarChecks withOffset withEnclosure
  InstanceScalars.certificate InstanceData.Reduction.certificate ReductionAdjoint.certificate
  LinkedPotentials.certificate RowFamily.certificate CellMesh.certificate

section
variable {n width c e m degree terms : ℕ}
variable (s : Layout n width c e m) (extra : ℕ)
local notation "P" => Data s extra
local notation "input" => instanceInput s extra
variable (blocks : ScalarTail.Blocks s P degree terms)
  (a : Programs P n (parameters s)) (reps : Finset (ℤ × ℤ)) (secants : SecantTable s.weights.bounds.labels)
  (src : Sources s P) (shells : ℕ) (offset : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])
  (w : (withScalarChecks s extra blocks a reps secants src shells offset).witness)

local notation "eval" => ReductionDefectEnergy.defectProgram s.base
local notation "v" => instanceOfScalarChecks s extra blocks a reps secants src shells offset w
local notation "rowW" => scalarRowsWitness s extra blocks a reps secants src shells offset w
local notation "source" => scalarSources s extra blocks src

def scalarPairingWitness : (ReductionDefectPairing.certificate s.base eval degree).witness :=
  ReductionDefectRowsPacked.parentWitness s.base eval degree terms
    (ReductionDefectRowsPacked.nativeLayout s.base eval) rowW

local notation "pairW" => scalarPairingWitness s extra blocks a reps secants src shells offset w
local notation "energyW" => ReductionDefectPairing.baseWitness s.base eval degree pairW

theorem scalarPairingWitness_value :
    (pairW).val = PotentialEntry.read (ScalarTail.pairingInput s input blocks) w.val := by
  change AppendBlock.baseData (DefectRowsPacked.width (ReductionDefectRowsPacked.rowCount s.base) terms)
    (rowW).val = _
  rw [scalarRowsWitness_value s extra blocks a reps secants src shells offset w]
  exact ScalarTail.rows_base s input blocks w.val

theorem scalarEnergyWitness_value :
    (energyW).val = PotentialEntry.read (ScalarTail.energyInput s input blocks) w.val := by
  change AppendBlock.baseData (ReductionActuatorPairing.blockWidth s.base degree) (pairW).val = _
  rw [scalarPairingWitness_value]
  exact ScalarTail.pairing_base s input blocks w.val

theorem scalarBudgetWitness_value :
    ReductionDefectEnergy.baseData s.base (energyW).val = PotentialEntry.read (ScalarTail.budgetInput s input blocks) w.val := by
  rw [scalarEnergyWitness_value]
  exact ScalarTail.energy_base s input blocks w.val

theorem scalarPairingCaps_value :
    (ReductionDefectPairing.pairingWitness s.base eval degree pairW).val =
      PotentialEntry.read (ScalarTail.actuatorPairingInput s input blocks) w.val := by
  change ReductionActuatorPairing.pairingData s.base degree (ReductionDefectPairing.reductionInput s.base)
    (pairW).val = _
  rw [scalarPairingWitness_value]
  exact (ScalarTail.actuator_pairing_read s input blocks w.val).symm

theorem scalarInstancePrefix_value :
    (InstanceScalars.instanceWitness s v).val = (source).data w.val := by
  let checked := cellsOfEnclosure s extra a reps secants
    (enclosureOfOffset s extra a reps secants src shells offset
      (offsetOfScalarChecks s extra blocks a reps secants src shells offset w))
  change (reductionWitness checked).val = PotentialEntry.read (reductionInput s extra) checked.val
  exact reductionWitness_val checked

/-- Both defect caps are installed from the very same packed budget read by the checked suffix. -/
theorem scalarBudgetAgreement_of_witness (B : ReductionEntries (parameters s)) :
    let seed := InstanceData.Reduction.Native.decodedData s source w.val reps B.offset
    let count := InstanceData.Reduction.Native.mesh_count s source w.val reps B.offset
    InstanceScalars.DefectBudgetAgreement s v reps seed count B (ReductionDefectEnergy.baseData s.base (energyW).val) := by
  rw [scalarBudgetWitness_value]
  apply InstanceData.Reduction.Native.scalar_budget_agreement s (nativeSources s extra src)
    (ScalarTail.budgetInput s input blocks) w.val v
  · exact scalarInstancePrefix_value s extra blocks a reps secants src shells offset w
  · rw [instanceOfScalarChecks_value]
    exact ScalarTail.budget_base s input blocks w.val

/-- The evaluator compiled by the energy branch reads precisely the same linked reduction as the offset branch. -/
theorem scalarDefectProgram_read (q : Fin (parameters s) → ℝ) (σ : ℝ) (y : Space) :
    (eval).eval (AdjointDefectEnclosure.sampleArgs (ReductionDefectEnergy.baseData s.base (energyW).val) q σ y) =
      (OffsetEnclosure.defectProgram s.base.base.base).eval
        (AdjointDefectEnclosure.sampleArgs
          (ReductionAdjoint.reductionData s.base (InstanceData.Reduction.root s ((source).data w.val))) q σ y) := by
  have samePrefix := scalarInstancePrefix_value s extra blocks a reps secants src shells offset w
  change AppendBlock.baseData (ActuatorEnergyCandidate.arity (InstanceScalars.shape s))
    (AppendBlock.baseData 8 (v).val) = (source).data w.val at samePrefix
  rw [instanceOfScalarChecks_value] at samePrefix
  rw [scalarBudgetWitness_value, ← samePrefix]
  exact ScalarTail.defect_program_read s input blocks w.val q σ y

end

end
end AlpogeBuckmaster.Translation.CellReduction
