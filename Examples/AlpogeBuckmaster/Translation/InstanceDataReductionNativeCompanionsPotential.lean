import Translation.AssemblyPotentialNativeCredit
import Translation.CellReductionChargeCertificate
import Translation.InstanceDataReductionNativeInputs
import Translation.InstanceDataReductionModel

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates Breakdown Breakdown.CertCell CellCalculus Assembly
open AssemblyPotential AssemblyElimination AssemblyCellBlocks
noncomputable section

variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a) (w : Tensor P)

local notation "L" => a.cells.forReduction s a.reduction
local notation "B" => entries s a v.shells v.offset w
local notation "d" => replayData s a w v.reps B
local notation "same" => cellMesh s a w v.reps B
local notation "I" => v.inputs s a w
local notation "Q" => CellCalculusRecord.FiniteLayout.withCharges L w d same
local notation "R" => CellCalculusRecord.FiniteLayout.decodeWithPins L w d same

set_option maxHeartbeats 600000 in
/-- The potential checks use the exact assembly variable axes installed in
the native dependent record. -/
def InputLayout.potentialAxes :
    let u := I
    Axes u.D u.R := by
  dsimp only [InputLayout.inputs]
  exact v.cellPlan.axes L w d same

set_option maxHeartbeats 1200000 in
/-- The existing reduction model supplies the polynomial support facts for
the same charged data record used by the potential checks. -/
theorem InputLayout.potentialModel : InstanceModel.ModelFacts Q := by
  have h : InstanceModel.ModelFacts d :=
    Reduction.model_facts s (a.data w) v.reps (decodedData s a w v.reps (B).offset)
      (mesh_count s a w v.reps (B).offset) B
  exact ⟨h.conjugate_closed,h.velocity_off_labels,h.vorticity_off_labels,
    h.strain_off_labels,h.vorticityGrad_off_labels⟩

private def PotentialSupport
    (x : Σ A : CellLayerData k C e m, CellCalculusEntry A) : Prop :=
  InstanceModel.ModelFacts x.1 ∧ RegionChecks x.1 ∧
    (∀ K, ∃ cut, x.2.long K = CellModelSplit.zeroLong cut) ∧
    (∀ K ι, ι ∉ x.1.mesh.resolved K →
      Real.sqrt (7 / 2) ≤ (x.2.entryCharges K ι).stretchConst) ∧
    (∀ j, Bridge.IsCreditPatch (x.2.creditPatch j))

private theorem inputPair_eq :
    let u := I
    (⟨u.D, u.R⟩ : Σ A : CellLayerData (parameters s) (Fin c) e m, CellCalculusEntry A) = ⟨Q,R⟩ := by
  dsimp only [InputLayout.inputs]

set_option maxHeartbeats 800000 in
private theorem potentialSupport
    (chargePass : IncludedAt w (L).chargeCertificate.premise (L).chargeCertificate.conclusion)
    (mesh : IsCellMesh (d).mesh)
    (creditProgram : CellReductionCredit.NativeProgram L tests data)
    (creditPass : IncludedAt w creditProgram.certificate.premise creditProgram.certificate.conclusion)
    (region : RegionRows L w d same) :
    let u := I
    PotentialSupport (⟨u.D,u.R⟩ : Σ A : CellLayerData (parameters s) (Fin c) e m, CellCalculusEntry A) := by
  intro u
  let witness : creditProgram.certificate.witness := ⟨w,creditPass⟩
  have charges := (L).chargeChecks_of_pass w chargePass
  have native : PotentialSupport (⟨Q,R⟩ : Σ A : CellLayerData (parameters s) (Fin c) e m, CellCalculusEntry A) :=
    ⟨v.potentialModel s a w,
      RegionRows.checked L w d same region mesh charges.1 charges.2,
      AssemblyPotential.Packed.long_zero L w d same,
      AssemblyPotential.Packed.stretch_of_table L w d same charges.1,
      AssemblyPotential.Packed.credit_of_patch_checks L w d same
        (AssemblyPotential.Packed.nativePatchChecks creditProgram witness)⟩
  exact Eq.mp (congrArg PotentialSupport (inputPair_eq s a v w).symm) native

set_option maxHeartbeats 1600000 in
/-- Transport the checked charge views to the actual companion. The model,
potential projection, and band fields are those of the shared native inputs. -/
theorem InputLayout.potential_of_pass
    (chargePass : IncludedAt w (L).chargeCertificate.premise (L).chargeCertificate.conclusion)
    (mesh : IsCellMesh (d).mesh)
    (creditProgram : CellReductionCredit.NativeProgram L tests data)
    (creditPass : IncludedAt w creditProgram.certificate.premise creditProgram.certificate.conclusion)
    (region : RegionRows L w d same) :
    let u := I
    let Y := u.Y
    ∀ {rangeWidth : Fin u.D.mesh.count → ℕ}
      (columns : ∀ K, RangeColumn u.T K ≃ Fin (rangeWidth K))
      (moments : MomentViews P (v.potentialAxes s a w) Y.coupling)
      (creditLabel : Fin u.R.creditCount → ℤ × ℤ),
      NativeBudgets Y.assembly Y.coupling creditLabel →
      RangeMomentChecks Y.assembly Y.rows rangeWidth columns moments w → EntryReplay Y := by
  intro u Y rangeWidth columns moments creditLabel budgets checked
  obtain ⟨model,physical,long,stretch,credit⟩ :=
    potentialSupport s a v w chargePass mesh creditProgram creditPass region
  have canonical : Canonical Y.coupling := by
    dsimp only [Y, u, InputLayout.inputs, AssemblyCellBlocks.Packed.CoverViews.rawEntries]
    exact v.assembly.canonical L w d same
  exact ⟨canonical,model,credit,
    ⟨P,v.potentialAxes s a w,w,rangeWidth,columns,moments,creditLabel,
      budgets.checked physical long stretch,checked⟩⟩

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
