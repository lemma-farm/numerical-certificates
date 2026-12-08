import Translation.CellReductionScalarProofInputs
import Translation.CellReductionScalarSigns
import Translation.ReductionDefectRowsNative
import Translation.InstanceScalarsClauses
import Translation.InstanceScalarsRetention

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation MeasureTheory
open InstanceData.Reduction (Layout parameters)
open InstanceData.Reduction.Native (Sources)
open private replay_defect replay_rows budget_caps from Translation.CellReductionScalarBudgets
noncomputable section
set_option hygiene false
set_option maxHeartbeats 650000
attribute [local irreducible] withScalarChecks withOffset withEnclosure
  InstanceScalars.certificate InstanceData.Reduction.certificate ReductionAdjoint.certificate
  LinkedPotentials.certificate RowFamily.certificate CellMesh.certificate
  InstanceData.Reduction.Native.replayData InstanceData.Reduction.Native.decodedData

private theorem withBounds_eq (E T : CellLayerData k C e m) (x : Tensor (DefectBudgetCandidate.Data a))
    (core : E = T)
    (h₀ : T.cert.defectBound = fun _ => AppendBlock.blockData a x (vecCoord 0))
    (h₁ : T.cert.defectRowBound = fun _ => AppendBlock.blockData a x (vecCoord 1)) :
    {E with cert := DefectBudgetCandidate.withBounds x E.cert} = T := by
  subst E
  unfold DefectBudgetCandidate.withBounds
  dsimp only
  rw [← h₀, ← h₁]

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
local notation "source" => scalarSources s extra blocks src
local notation "v" => instanceOfScalarChecks s extra blocks a reps secants src shells offset w
local notation "rowW" => scalarRowsWitness s extra blocks a reps secants src shells offset w
local notation "pairW" => scalarPairingWitness s extra blocks a reps secants src shells offset w
local notation "energyW" => ReductionDefectPairing.baseWitness s.base eval degree pairW
local notation "rawBudget" => ReductionDefectEnergy.baseData s.base (Subtype.val energyW)
local notation "B" => InstanceData.Reduction.Native.entries s source shells offset w.val
local notation "seed" => InstanceData.Reduction.Native.decodedData s source w.val reps (ReductionEntries.offset B)
local notation "count" => InstanceData.Reduction.Native.mesh_count s source w.val reps (ReductionEntries.offset B)
local notation "full" => InstanceScalars.decodedData s v reps seed count B
local notation "native" => InstanceData.Reduction.Native.decodePacked s source shells offset w.val reps
local notation "oldSeed" => InstanceScalars.reductionSeed s v seed count
local notation "oldCount" => InstanceScalars.reductionSeed_count s v seed count

theorem scalarReplay_of_witness : full = native :=
  InstanceData.Reduction.Native.scalar_replay_eq s source w.val v
    (scalarInstancePrefix_value s extra blocks a reps secants src shells offset w) reps B

section
attribute [local irreducible] InstanceScalars.decodedData ReductionScalars.decodedData
  CertificateScalars.installData

set_option maxHeartbeats 300000 in
private theorem scalar_core_replay :
    ReductionScalars.decodedData s.base (ReductionScalarBudgets.baseData s.base rawBudget)
      reps oldSeed oldCount B = full :=
  let same := scalarBudgetAgreement_of_witness s extra blocks a reps secants src shells offset w B
  (congrArg (fun x => ReductionScalars.decodedData s.base x reps oldSeed oldCount B) same.base_eq).trans
    ((InstanceScalars.projected_install s v reps seed count B).trans
      (InstanceScalars.installData_eq s v reps seed count B))

set_option maxHeartbeats 300000 in
private theorem scalar_budget_caps :
    PotentialEntry.read (source).defectCaps w.val =
      AppendBlock.blockData (ReductionScalarBudgets.prefixWidth s.base) rawBudget :=
  let budgetRead := scalarBudgetWitness_value s extra blocks a reps secants src shells offset w
  (budget_caps s (nativeSources s extra src) (ScalarTail.budgetInput s input blocks) w.val).trans
    (congrArg (AppendBlock.blockData (ReductionScalarBudgets.prefixWidth s.base)) budgetRead.symm)

set_option maxHeartbeats 300000 in
private theorem scalar_bounds_replay :
    (full).cert.defectBound = (fun _ => AppendBlock.blockData (ReductionScalarBudgets.prefixWidth s.base)
      rawBudget (vecCoord 0)) ∧
    (full).cert.defectRowBound = (fun _ => AppendBlock.blockData (ReductionScalarBudgets.prefixWidth s.base)
      rawBudget (vecCoord 1)) := by
  have replay := scalarReplay_of_witness s extra blocks a reps secants src shells offset w
  have exactCaps := scalar_budget_caps s extra blocks a reps secants src shells offset w
  exact ⟨(congrArg (fun D : CellLayerData (parameters s) (Fin c) e m => D.cert.defectBound) replay).trans
      ((replay_defect s source w.val reps B).trans
        (congrArg (fun x (_ : Fin (parameters s) → ℝ) => x (vecCoord 0)) exactCaps)),
    (congrArg (fun D : CellLayerData (parameters s) (Fin c) e m => D.cert.defectRowBound) replay).trans
      ((replay_rows s source w.val reps B).trans
        (congrArg (fun x (_ : Fin (parameters s) → ℝ) => x (vecCoord 1)) exactCaps))⟩

set_option maxHeartbeats 300000 in
private theorem budget_replay :
    ReductionScalarBudgets.decodedData s.base rawBudget reps oldSeed oldCount B = full := by
  have core := scalar_core_replay s extra blocks a reps secants src shells offset w
  have bounds := scalar_bounds_replay s extra blocks a reps secants src shells offset w
  exact withBounds_eq _ full rawBudget core bounds.1 bounds.2

end

set_option maxRecDepth 1300 in
set_option maxHeartbeats 400000 in
/-- All scalar residuals and allowances are supplied by the same parent that
passes the cell and offset checks. The field hypothesis identifies the concrete
moving evaluator with the weak defect on physical slices. -/
theorem certificateClauses_of_scalarChecks
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (x : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs x.val)
    (F : GivenShapeEntry (parameters s)) (N : CoerciveNumbers)
    (domain : CertificateScalars.DomainFrame (native).cert)
    (field : ∀ q ∈ (native).cert.params, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ᵐ y : Space ∂volume,
      OffsetEnclosure.defectAt s.base.base.base
        (ReductionAdjoint.reductionData s.base (InstanceData.Reduction.root s ((source).data w.val)))
        (OffsetEnclosure.defectProgram s.base.base.base) q t y = (native).cert.defect q t y) :
    CertificateClauses (native).cert := by
  have replay := scalarReplay_of_witness s extra blocks a reps secants src shells offset w
  have dom : CertificateScalars.DomainFrame (full).cert := by rw [replay]; exact domain
  have inst := (InstanceData.Reduction.instance_of_witness regularity agree s (InstanceScalars.instanceWitness s v)
    reps (CertificateScalars.ambientData (InstanceScalars.shape s) (InstanceScalars.rawShape s (v).val) seed)
    count N B).1
  have budgetReplay := budget_replay s extra blocks a reps secants src shells offset w
  have rows : Instance.IsRowInstance
      (ReductionScalarBudgets.decodedData s.base rawBudget reps oldSeed oldCount B)
      (InstanceData.Reduction.instanceData s (InstanceScalars.instanceWitness s v).val).rowWeightMax := by
    rw [budgetReplay]
    exact inst.base.row_instance
  have checkedRows := ReductionDefectRowsPacked.nativeNormalizedChecks s.base eval degree terms rowW
    reps oldSeed oldCount B rows
  change DefectRows.NormalizedChecks (ReductionScalarBudgets.decodedData s.base rawBudget reps oldSeed oldCount B)
    (ReductionDefectEnergy.evaluatedDefect s.base eval (energyW).val) terms at checkedRows
  rw [budgetReplay] at checkedRows
  have evaluates : ReductionDefectEnergy.Evaluates s.base eval (energyW).val (full).cert := by
    rw [replay]
    intro q hq t ht
    filter_upwards [field q hq t ht] with y hy
    change WithLp.toLp 2 (fun i => ((eval).eval (AdjointDefectEnclosure.sampleArgs rawBudget q t y)).get .here (vecCoord i)) =
      (native).cert.defect q t y
    rw [scalarDefectProgram_read s extra blocks a reps secants src shells offset w q t y]
    exact hy
  have inclusion := scalarInclusion_of_witness s extra blocks a reps secants src shells offset w
  rw [← scalarPairingCaps_value] at inclusion
  have signs := scalarAdjointDefect_nonneg s extra blocks a reps secants src shells offset w
  rw [← replay] at inclusion signs ⊢
  exact InstanceScalars.certificateClauses_of_domain s v reps seed count B regularity agree F N dom
    eval degree terms pairW (scalarBudgetAgreement_of_witness s extra blocks a reps secants src shells offset w B)
    (scalarStiffWitness s extra blocks a reps secants src shells offset w)
    (scalarStiffWitness_value s extra blocks a reps secants src shells offset w)
    evaluates checkedRows inclusion signs

end

end
end AlpogeBuckmaster.Translation.CellReduction
