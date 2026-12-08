import Certificate.CellReductionScalarTail
import Translation.CellReductionJoin
import Translation.InstanceScalarsProjection
import Translation.ReductionDefectPairing
import Translation.ReductionDefectEnergyView
import Translation.ReductionDefectRowsPacked

namespace AlpogeBuckmaster.Translation.CellReduction.ScalarTail
open NumericalCertificates RealNode ComplexNode Breakdown
open Breakdown.CertCell Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation
open InstanceData.Reduction (Layout parameters)
open private appendView from Certificate.CellReductionScalarTail
open private one from Translation.AppendBlock
open private pairingInput_eval from Translation.ReductionActuatorPairingOn
noncomputable section

private theorem append_read (head : TensorMap [P] [CVec a]) (tail : TensorMap [P] [Vec b]) (w : Tensor P) :
    PotentialEntry.read (appendView head tail) w = AdjointEnclosure.packData (PotentialEntry.read head w) (PotentialEntry.read tail w) := by
  unfold appendView PotentialEntry.read
  rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, one (head.eval _), one (tail.eval _)]
  rfl

private theorem append_prefix (head : TensorMap [P] [CVec a]) (tail : TensorMap [P] [Vec b]) (w : Tensor P) :
    AppendBlock.baseData b (PotentialEntry.read (appendView head tail) w) = PotentialEntry.read head w := by
  rw [append_read, AdjointEnclosure.pack_prefix]

private theorem append_suffix (head : TensorMap [P] [CVec a]) (tail : TensorMap [P] [Vec b]) (w : Tensor P) :
    AppendBlock.blockData a (PotentialEntry.read (appendView head tail) w) = PotentialEntry.read tail w := by
  rw [append_read, AdjointEnclosure.pack_suffix]

section
variable (s : Layout n width c e m) (input : TensorMap [P] [InstanceScalars.Data s])
  (blocks : Blocks s P degree terms) (w : Tensor P)

theorem scalar_read :
    PotentialEntry.read (scalarInput s input) w = InstanceScalars.projectedData s (PotentialEntry.read input w) := by
  rw [scalarInput, PotentialEntry.read_pipe]
  rfl

theorem budget_base :
    ReductionScalarBudgets.baseData s.base (PotentialEntry.read (budgetInput s input blocks) w) =
      InstanceScalars.projectedData s (PotentialEntry.read input w) :=
  (append_prefix (scalarInput s input) blocks.caps w).trans (scalar_read s input w)

theorem budget_caps :
    AppendBlock.blockData (ReductionScalarBudgets.prefixWidth s.base) (PotentialEntry.read (budgetInput s input blocks) w) =
      PotentialEntry.read blocks.caps w :=
  append_suffix (scalarInput s input) blocks.caps w

theorem energy_base :
    ReductionDefectEnergy.baseData s.base (PotentialEntry.read (energyInput s input blocks) w) =
      PotentialEntry.read (budgetInput s input blocks) w :=
  append_prefix (budgetInput s input blocks) blocks.heights w

theorem pairing_base :
    AppendBlock.baseData (ReductionActuatorPairing.blockWidth s.base degree) (PotentialEntry.read (pairingInput s input blocks) w) =
      PotentialEntry.read (energyInput s input blocks) w :=
  append_prefix (energyInput s input blocks) blocks.pairings w

theorem rows_base :
    AppendBlock.baseData (DefectRowsPacked.width (ReductionDefectRowsPacked.rowCount s.base) terms)
      (PotentialEntry.read (rowsInput s input blocks) w) = PotentialEntry.read (pairingInput s input blocks) w :=
  append_prefix (pairingInput s input blocks) blocks.rows w

theorem actuator_pairing_read :
    PotentialEntry.read (actuatorPairingInput s input blocks) w =
      ReductionActuatorPairing.pairingData s.base degree (ReductionDefectPairing.reductionInput s.base)
        (PotentialEntry.read (pairingInput s input blocks) w) := by
  rw [actuatorPairingInput, PotentialEntry.read_pipe]
  exact congrArg (fun x : Tuple Tensor [ReductionActuatorPairing.Data s.base degree] => x.get .here)
    (pairingInput_eval s.base degree (ReductionDefectPairing.reductionInput s.base)
      (PotentialEntry.read (pairingInput s input blocks) w))

/-- The finite moving-field program reads the original reduction prefix. -/
theorem defect_program_read (q : Fin (parameters s) → ℝ) (σ : ℝ) (y : Space) :
    let raw : Tensor (InstanceData.Reduction.Data s) := AppendBlock.baseData (ActuatorEnergyCandidate.arity (InstanceScalars.shape s))
      (AppendBlock.baseData 8 (PotentialEntry.read input w))
    (ReductionDefectEnergy.defectProgram s.base).eval
      (AdjointDefectEnclosure.sampleArgs (PotentialEntry.read (budgetInput s input blocks) w) q σ y) =
    (OffsetEnclosure.defectProgram s.base.base.base).eval
      (AdjointDefectEnclosure.sampleArgs (ReductionAdjoint.reductionData s.base
        (InstanceData.Reduction.root s raw)) q σ y) := by
  dsimp only
  rw [ReductionDefectEnergy.defectProgram_eval, budget_base, InstanceScalars.projected_base]
  rfl

end

section
variable (s : Layout n width c e m) (input : TensorMap [P] [InstanceScalars.Data s])
  (blocks : Blocks s P degree terms) (parent : Certificate P T)
  (v : (certificate s input blocks parent).witness)

def parentWitness : parent.witness :=
  firstWitness _ _ _ _ (firstWitness _ _ _ _ v)

def rowsWitness : (RowsCertificate s degree terms).witness :=
  lastWitness _ _ _ _ (firstWitness _ _ _ _ v)

def stiffOnlyWitness : (stiffOnly s.base).witness :=
  lastWitness _ _ _ _ v

attribute [local irreducible] Region.Mem ReductionScalars.certificate

set_option maxHeartbeats 800000 in
def stiffWitness : (ReductionScalarsStiff.certificate s.base).witness := by
  let rows := rowsWitness s input blocks parent v
  let stiff := stiffOnlyWitness s input blocks parent v
  let program := ReductionDefectEnergy.defectProgram s.base
  let packed := ReductionDefectRowsPacked.parentWitness s.base program degree terms
    (ReductionDefectRowsPacked.nativeLayout s.base program) rows
  let scalar := ReductionDefectPairing.scalarWitness s.base program degree packed
  refine ⟨stiff.val, ?_⟩
  intro xs pre
  have same : scalar.val = stiff.val := by
    change ReductionScalarBudgets.baseData s.base
      (ReductionDefectEnergy.baseData s.base
        (AppendBlock.baseData (ReductionActuatorPairing.blockWidth s.base degree)
          (AppendBlock.baseData
            (DefectRowsPacked.width (ReductionDefectRowsPacked.rowCount s.base) terms)
            (PotentialEntry.read (rowsInput s input blocks) v.val)))) =
      PotentialEntry.read (scalarInput s input) v.val
    rw [rows_base, pairing_base, energy_base, budget_base, scalar_read]
  let b := ReductionScalars.certificate s.base
  have base : b.conclusion.Mem stiff.val xs := same ▸ scalar.property xs (same.symm ▸ pre)
  exact (Region.inter_mem _ _ _ _).2 ⟨base, stiff.property xs pre⟩

end

end
end AlpogeBuckmaster.Translation.CellReduction.ScalarTail
