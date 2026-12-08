import Translation.AssemblyPotentialCover
import Translation.AssemblyCellCouplingStatic
import Translation.AssemblyGammaNativeCertificate
import Translation.InstanceDataModel
import Translation.TreeGaugeStack
import Translation.TreeGaugeEndpointCodes
import Translation.CellReductionCreditScalar

namespace AlpogeBuckmaster.Translation.AssemblyPotential.Packed

open NumericalCertificates RealNode
open TreeCandidate.Program (Values)
open AssemblyGamma.NativeCertificate (Tests Tested positive positive_sound)
open Breakdown.CertCell Assembly CellCalculus CellCalculusRecord
open AssemblyCellBlocks AssemblyCellBlocks.Packed
open CellReductionCredit (constant scalarAt constant_eval)
open private flagSet from Translation.AssemblyCellBlocks
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 750000
set_option maxRecDepth 2400
set_option synthInstance.maxSize 1024

variable {shift : RowShift.Layout n} {p : CellPlan n} (l : FiniteLayout P shift k)
  (v : p.Inputs P l.rowCount k) (model : InstanceModel.Layout n)
  (given : Finset (ℤ × ℤ)) (order : ℕ) (credits : Fin l.patchCount → ℤ × ℤ)

def coverLeakModes (K : Fin n) : Finset (ℤ × ℤ) :=
  (p.modes K).filter fun ι =>
    (p.cell l.rowCount K).lookup (fun i => (v.codes K).labelFlags i 0) ι ≠ 0

def coverModelSupport (K : Fin n) : Finset (ℤ × ℤ) :=
  InstanceModel.labels model K .velocity ∪ InstanceModel.labels model K .vorticity ∪
    InstanceModel.labels model K .strain ∪ InstanceModel.labels model K .vorticityGrad

def coverHarmonics (K : Fin n) : Finset (ℤ × ℤ) :=
  AssemblyCouplingPacked.selected (p.cell l.rowCount K) (v.couplingCodes K).harmonicLabels

def coverGroupModes (K : Fin n) (i : Fin (v.couplingCodes K).groups) : Finset (ℤ × ℤ) :=
  AssemblyCouplingPacked.selected (p.cell l.rowCount K) ((v.couplingCodes K).groupModes i)

def coverGroupPartners (K : Fin n) (i : Fin (v.couplingCodes K).groups) : Finset (ℤ × ℤ) :=
  AssemblyCouplingPacked.selected (p.cell l.rowCount K) ((v.couplingCodes K).groupPartners i)

def coverGroupHarmonics (K : Fin n) (i : Fin (v.couplingCodes K).groups) : Finset (ℤ × ℤ) :=
  AssemblyCouplingPacked.selected (p.cell l.rowCount K) ((v.couplingCodes K).groupHarmonics i)

section
variable (w : Tensor P) (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (K : Fin D.mesh.count)
local notation "J" => K.cast (congrArg CellMesh.count same).symm
local notation "Q" => l.withCharges w D same
local notation "pot" => (AssemblyCouplingPacked.decode (v.couplingLayout l w D same) w).potential K

theorem coverLeakModes_at (actuator : Fin D.mesh.count → ℕ → ℝ → Breakdown.Space → Breakdown.Space) :
    ((decodeAssembly (p.axes l w D same) (v.blockTables l w D same) actuator).blocks K).leakModes =
      coverLeakModes l v J := by
  let axes := p.axes l w D same
  let view := (p.width_axes l w D same).symm ▸ v.blocks
  change flagSet (axes.cell K)
    (TreeCandidate.Program.read (TreeCandidate.Packed.intMatrix (v.codes J).labelFlags)
      (TreeCandidate.Program.read view w)) 0 = _
  have h := TreeGaugePhysical.intMatrix_read (v.codes J).labelFlags (TreeCandidate.Program.read view w)
  exact congrArg (fun t => flagSet (axes.cell K) t 0) h

theorem coverHarmonics_at : (pot).harmonicLabels = coverHarmonics l v J := rfl

theorem coverGroupPartners_at (i : Fin (pot).groupCount) :
    (pot).groupPartners i = coverGroupPartners l v J i := rfl
end

local notation "cm" K => shift.mesh.cells K

/-- Label, group and lattice checks use only the finite metadata of the
native mesh, polynomial model, coupling dictionary and credit patches. -/
def CoverLabelChecks : Prop :=
  (∀ K, ∀ ι : coverLeakModes l v K, ι.1 ∉ (cm K).resolved ∧ ι.1 ∉ (cm K).band) ∧
  (∀ K i, ∀ ι : coverGroupPartners l v K i, ι.1 ∉ (cm K).resolved ∧ ι.1 ∉ (cm K).band) ∧
  (∀ K, ∀ ι : (cm K).resolved, ∀ α : coverModelSupport model K,
    ι.1 - α.1 ∈ (cm K).resolved ∨ ι.1 - α.1 ∈ (cm K).band ∨
    ∃ i, ι.1 ∈ coverGroupModes l v K i ∧ ι.1 - α.1 ∈ coverGroupPartners l v K i ∧
      -α.1 ∈ coverGroupHarmonics l v K i) ∧
  (∀ K i, ∀ β : coverGroupHarmonics l v K i, -β.1 ∈ coverHarmonics l v K) ∧
  (∀ K i j, ∀ β : coverGroupHarmonics l v K i, β.1 ∉ coverGroupHarmonics l v K j ∨ i = j) ∧
  (∀ K, ∀ α : coverHarmonics l v K, labelHarmonic order α.1 ∈ given) ∧
  (∀ K, ∀ β : given, β.1 ∈ (coverHarmonics l v K).image (labelHarmonic order)) ∧
  (∀ K, ∀ α : coverModelSupport model K, α.1 ∈ coverHarmonics l v K) ∧
  (∀ j, labelHarmonic order (credits j) = flipLabel (l.patch j).label ∧ (l.patch j).label ≠ 0) ∧
  (∀ K j, ∀ ι : ((cm K).resolved ∪ (cm K).band : Finset (ℤ × ℤ)),
    labelHarmonic order ι.1 ≠ flipLabel (l.patch j).label ∧
    labelHarmonic order ι.1 ≠ -(flipLabel (l.patch j).label))

private instance : Decidable (CoverLabelChecks l v model given order credits) := by
  unfold CoverLabelChecks
  infer_instance

private def coverLabelMap : Values P (Vec 1) :=
  TreeGaugePhysical.stackScalars fun _ => constant
    (if CoverLabelChecks l v model given order credits then 1 else 0)

def coverLabelRegion : Region P (Tests 0) :=
  positive (coverLabelMap l v model given order credits)

theorem coverLabelRegion_sound (w : Tensor P)
    (pass : Tested (coverLabelRegion l v model given order credits) w) :
    CoverLabelChecks l v model given order credits := by
  have result := positive_sound _ w pass .nil trivial
  have margin := result.1 (vecCoord 0)
  change 0 < TreeCandidate.Program.read (coverLabelMap l v model given order credits) w (vecCoord 0) at margin
  rw [coverLabelMap, TreeGaugePhysical.stackScalars_read] at margin
  change 0 < scalarAt (constant (if CoverLabelChecks l v model given order credits then 1 else 0)) w at margin
  rw [constant_eval] at margin
  by_contra hn
  simp [hn] at margin

end
end AlpogeBuckmaster.Translation.AssemblyPotential.Packed
