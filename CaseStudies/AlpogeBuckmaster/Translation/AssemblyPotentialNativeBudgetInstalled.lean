import Translation.AssemblyPotentialNativeCornerMatches
import Translation.AssemblyPotentialNativeBudgetSchedule
import Translation.AssemblyPotentialNativeLocalInstalled
import Translation.AssemblyPotentialNativeReferenceLabels
import Translation.AssemblyPotentialNativeWaveInstalled
import Translation.InstanceDataReductionNativeCompanionsPotential
import Translation.CellReductionCoverCertificate

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode Breakdown Breakdown.CertCell Assembly CellCalculus
open CellReduction (SharedRows)
open CellCalculusRecord
open AssemblyPotential AssemblyPotential.Packed
open private packedCreditLabels from Translation.AssemblyPotentialNativeReferenceLabels
noncomputable section
set_option hygiene false

private theorem exteriorBudget_of_credit {shift : RowShift.Layout n}
    (layout : FiniteLayout P shift k) (w : Tensor P) (raw : CellLayerData k (Fin c) e m)
    (same : layout.toLayout.mesh w = raw.mesh)
    {A : AssemblyEntry (layout.withCharges w raw same) (layout.decodeWithPins w raw same)}
    {Q : CouplingEntries (layout.withCharges w raw same) (layout.decodeWithPins w raw same)}
    {labels : Fin (layout.decodeWithPins w raw same).creditCount → ℤ × ℤ}
    (corners : CornerBudgetChecks layout w raw same A Q labels) (mesh : IsCellMesh raw.mesh)
    (credit : CellReductionCredit.NativeProgram layout tests data)
    (pass : IncludedAt w credit.certificate.premise credit.certificate.conclusion) :
    ExteriorChecks A Q labels :=
  CornerBudgetChecks.exterior_sound layout w raw same corners mesh
    (credit_of_native_witness credit ⟨w, pass⟩ raw same)


section PackedBudgets
open AssemblyCellBlocks.Packed (CellPlan)

variable {n k c e m : ℕ} {P : TensorTy} {shift : RowShift.Layout n}
    (cells : FiniteLayout P shift k) {plan : CellPlan n} (views : plan.Inputs P cells.rowCount k)
    (ms : InstanceModel.Layout n) (data : TensorMap [P] [InstanceModel.Data ms])
    (credits : Fin cells.patchCount → ℤ × ℤ)
    (w : Tensor P) (raw : CellLayerData k (Fin c) e m)
    (same : cells.toLayout.mesh w = raw.mesh)
    (actuator : Fin raw.mesh.count → ℕ → ℝ → Breakdown.Space → Breakdown.Space)

local notation "ops" => staticLocalOperands cells views ms data
local notation "charged" => cells.withCharges w raw same
local notation "calcEntry" => cells.decodeWithPins w raw same
local notation "axes" => plan.axes cells w raw same
local notation "assembly" => AssemblyCellBlocks.decodeAssembly (D := charged) (R := calcEntry) axes
  (views.blockTables cells w raw same) actuator
local notation "coupling" => AssemblyCouplingPacked.decode (D := charged) (R := calcEntry) («L» := axes)
  (views.couplingLayout cells w raw same) w
local notation "cellIndex" => fun K : Fin raw.mesh.count => K.cast (congrArg CellMesh.count same).symm
local notation "labels" => packedCreditLabels cells credits w raw same
local notation "cornerCert" => cornerBudgetCertificate cells views ms data credits

set_option allowUnsafeReducibility true in
attribute [local reducible] FiniteLayout.withCharges

attribute [local irreducible] Region.Mem AssemblyCellBlocks.decodeAssembly in
set_option maxRecDepth 2400 in
set_option maxHeartbeats 700000 in
private theorem packedLocalExterior_of_pass
    (localPass : IncludedAt w (ops).certificate.premise (ops).certificate.conclusion)
    (cornerPass : IncludedAt w (cornerCert).premise (cornerCert).conclusion)
    (operands : (ops).Matches w assembly coupling cellIndex)
    (order : raw.azimuthOrder = shift.rows.azimuthOrder) (mesh : IsCellMesh raw.mesh)
    (creditProgram : CellReductionCredit.NativeProgram cells t g)
    (creditPass : IncludedAt w creditProgram.certificate.premise creditProgram.certificate.conclusion) :
    LocalChecks assembly coupling ∧ ExteriorChecks assembly coupling labels := by
  let loc : (ops).certificate.witness := ⟨w, localPass⟩
  let cornersPass : (cornerCert).witness := ⟨w, cornerPass⟩
  have support := cornerStaticSupport_at cells views ms data credits loc raw same actuator
  have bandAt := bandDemandMap_at cells views ms data loc raw same actuator operands
  have exteriorAt K ι j :=
    exteriorDemandMap_at cells views ms data loc raw same actuator operands K ι j order
  have corners := cornerBudgetCertificate_sound cells views ms data credits cornersPass raw same
    (A := assembly) (Q := coupling) labels support
    (fun K ι j => bandAt K ι.val j) (fun K ι j => exteriorAt K ι.val j)
  have band := CornerBudgetChecks.band_sound cells w raw same corners mesh
  have inside := (ops).sound (D := charged) (R := calcEntry) (A := assembly) (Q := coupling)
    loc cellIndex operands band
  have outside := exteriorBudget_of_credit cells w raw same
    (A := assembly) (Q := coupling) («labels» := labels) corners mesh creditProgram creditPass
  exact ⟨inside, outside⟩

end PackedBudgets

variable {n width c e m : ℕ}
variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
local notation "l" => a.cells.forReduction s a.reduction
local notation "model" => rowModelInput s a
local notation "O" => staticLocalOperands l v.assembly s.model model

variable (credit : Fin (l).patchCount → ℤ × ℤ)

variable (w : Tensor P)
local notation "I" => v.inputs s a w
local notation "A" => (I).Y.assembly
local notation "Q" => (I).Y.coupling
local notation "B" => entries s a v.shells v.offset w
local notation "D" => replayData s a w v.reps (B)
local notation "same" => cellMesh s a w v.reps (B)
local notation "J" => fun K : Fin (D).mesh.count => (Fin.cast (Eq.symm (congrArg CellMesh.count (same))) K : Fin n)
local notation "actuator" => AssemblyRows.cellActuatorModel ((l).withCharges w (D) (same))
local notation "A₀" => AssemblyCellBlocks.decodeAssembly (v.cellPlan.axes l w D same)
  (v.assembly.blockTables l w D same) actuator
local notation "Q₀" => AssemblyCouplingPacked.decode (v.assembly.couplingLayout l w D same) w

set_option allowUnsafeReducibility true in
attribute [local reducible] FiniteLayout.withCharges


attribute [local irreducible] Reduction.certificate Region.Mem AssemblyCellBlocks.decodeAssembly entries in
set_option maxRecDepth 3000 in
set_option maxHeartbeats 850000 in
private theorem localExteriorBudgets_of_pass
    (passed : ∀ c : Σ ts, Certificate P ts, c ∈ v.potentialBudgetRows s a credit →
      IncludedAt w c.2.premise c.2.conclusion)
    (reduction : (Reduction.certificate s).witness) (reductionAt : reduction.val = a.data w)
    (mesh : IsCellMesh (I).D.mesh)
    (creditProgram : CellReductionCredit.NativeProgram l t g)
    (creditPass : IncludedAt w creditProgram.certificate.premise creditProgram.certificate.conclusion) :
    LocalChecks A₀ Q₀ ∧ ExteriorChecks A₀ Q₀ (packedCreditLabels (l) credit w (D) (same)) := by
  let localCert := (O).certificate
  let cornerCert := cornerBudgetCertificate l v.assembly s.model model credit
  have localPass : IncludedAt w localCert.premise localCert.conclusion :=
    passed ⟨_,localCert⟩ List.mem_cons_self
  have cornerPass : IncludedAt w cornerCert.premise cornerCert.conclusion :=
    passed ⟨_,cornerCert⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
  have operands := v.potentialOperands_match s a w reduction reductionAt
  have order : (D).azimuthOrder = (rowLayout s).rowShift.rows.azimuthOrder := rfl
  have bareMesh : IsCellMesh (D).mesh := by
    simpa only [InputLayout.inputs, withCharges_eq] using mesh
  have budgets := packedLocalExterior_of_pass (l) v.assembly s.model model credit w (D) (same)
    actuator localPass cornerPass operands order bareMesh creditProgram creditPass
  exact budgets

attribute [local irreducible] Reduction.certificate Region.Mem AssemblyCellBlocks.decodeAssembly in
set_option maxRecDepth 3000 in
set_option maxHeartbeats 2000000 in
/-- Replay the native local and exterior budgets using the checked mesh and
the credit branch carried by the installed certificate. -/
theorem InputLayout.potentialBudgets_of_pass
    (passed : ∀ c : Σ ts, Certificate P ts, c ∈ v.potentialBudgetRows s a credit →
      IncludedAt w c.2.premise c.2.conclusion)
    (reduction : (Reduction.certificate s).witness) (reductionAt : reduction.val = a.data w)
    (mesh : IsCellMesh (I).D.mesh)
    (creditProgram : CellReductionCredit.NativeProgram l t g)
    (creditPass : IncludedAt w creditProgram.certificate.premise creditProgram.certificate.conclusion)
    (source : SourceChecks (A) (Q)) :
    NativeBudgets (A) (Q) (potentialCreditLabels s a v credit w) := by
  obtain ⟨localBudgets, exterior⟩ :=
    localExteriorBudgets_of_pass s a v credit w passed reduction reductionAt mesh creditProgram creditPass
  have cv := potentialCover_of_pass s a v credit w
    (passed ⟨_,potentialCoverCertificate s a v credit⟩
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have wave := v.waveChecks_of_pass s a w mesh
    (passed ⟨_,v.waveCertificate s a⟩
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  constructor
  · simp only [InputLayout.inputs, AssemblyCellBlocks.Packed.CoverViews.rawEntries]
    exact localBudgets
  · exact cv
  · exact wave.1
  · simp only [InputLayout.inputs, AssemblyCellBlocks.Packed.CoverViews.rawEntries, potentialCreditLabels]
    exact exterior
  · exact wave.2
  · exact source

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
