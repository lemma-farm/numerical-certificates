import Translation.AssemblyPotentialNativeWaveReplay
import Translation.AssemblyPotentialNativeWaveSchedule
import Translation.AssemblyRowFunctionalNativeBandDegree
import Translation.AssemblyRowFunctionalNativeBandViews
import Translation.AssemblyRowFunctionalNativeRowSource
import Translation.AssemblyCellCouplingStatic

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode ComplexNode
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis Assembly CellCalculus
open AssemblyRows (WeakMargins)
open AssemblyRows.NativeBand (modelCoefficientTerm modelCoefficientTerm_read tableCoeff)
open AssemblyPotential AssemblyPotential.WaveProgram
open AssemblyCellBlocks.Packed
open TreeCandidate.Program (read read_pipeMaps)
open TreeCandidate.Packed (fieldOffset realMatrix)
open CellReductionCredit (scalarAt ScalarMap)
open private waveGroupMap from Translation.AssemblyPotentialNativeWaveSchedule
open private modelDegree modelDegree_bound from Translation.AssemblyRowFunctionalNativeBandDegree
noncomputable section
set_option hygiene false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2400

variable {n width c e m : ℕ}
variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
local notation "l" => a.cells.forReduction s a.reduction
local notation "cs" => v.assembly
local notation "model" => rowModelInput s a

variable (w : Tensor P)
local notation "I" => v.inputs s a w
local notation "Q" => (I).Y.coupling
local notation "wave" => v.waveOperands s a

private theorem waveGroupMap_at (K : Fin n) (g : Fin ((wave).groups K)) (j : Fin 6) :
    scalarAt (waveGroupMap s a v K g j) w =
      let q := (Q).potential K
      ![q.groupStrain g, q.groupGrad g, q.groupBalance g, q.groupVel g, q.groupKappa g, q.groupCurl g] j := by
  let atGroup := fieldOffset 0 (AssemblyCouplingPacked.fields ((l).rowCount K)
    (Fintype.card (v.cellPlan.modes K)) ((cs).couplingCodes K).groups (parameters s)) 4
  let g' : Fin ((cs).couplingCodes K).groups := g
  let M : TensorMap [P] [Mat ((cs).couplingCodes K).groups 6] :=
    ((cs).coupling K).pipeMaps (realMatrix atGroup)
  refine (CellReductionPivot.entry_eval M w g' j).trans ?_
  change read (((cs).coupling K).pipeMaps (realMatrix atGroup)) w (pairCoord g' j) = _
  rw [read_pipeMaps]
  fin_cases j <;> rfl

private theorem waveModelCoeff_at (K : Fin n) (f : InstanceModel.Field)
    (ι : ℤ × ℤ) (j : ℕ) :
    let poly := InstanceModel.polynomial s.model (polynomialData s (a.data w)) K f ι j
    ∃ h : poly.deg ≤ modelDegree s.model K,
      tableCoeff (read (modelCoefficientTerm s.model model K f ι j (modelDegree s.model K)) w) =
        AssemblyRows.crossPad poly h := by
  have result (x : Tensor (InstanceModel.Data s.model)) (eq : read model w = x) :
      let poly := InstanceModel.polynomial s.model x K f ι j
      ∃ h : poly.deg ≤ modelDegree s.model K,
        tableCoeff (read (modelCoefficientTerm s.model model K f ι j (modelDegree s.model K)) w) =
          AssemblyRows.crossPad poly h := by
    subst x
    exact ⟨modelDegree_bound _ _ _ _ _ _, modelCoefficientTerm_read _ _ _ _ _ _ _ _ _⟩
  exact result _ (rowModelInput_at s a w)

private theorem waveOperands_match : (wave).Matches w (Q) where
  strain K ι i j := waveModelCoeff_at s a w K .strain ι (3*i.val+j.val)
  grad K ι i j := waveModelCoeff_at s a w K .vorticityGrad ι (3*i.val+j.val)
  labels _ := rfl
  groups _ := rfl
  harmonics _ _ := rfl
  shift _ _ := rfl
  strainCap K g := waveGroupMap_at s a v w K g 0
  gradCap K g := waveGroupMap_at s a v w K g 1
  kappa K g := waveGroupMap_at s a v w K g 4

theorem InputLayout.waveChecks_of_pass (mesh : IsCellMesh (I).D.mesh)
    (pass : IncludedAt w (v.waveCertificate s a).premise (v.waveCertificate s a).conclusion) :
    WaveChecks (Q) ∧
      ∀ K (α : (I).D.model.strain.labels K), ∀ p ∈ ((I).D.mesh.box K).rect,
        WeakMargins (fun ij : Fin 3 × Fin 3 =>
          -‖(I).D.model.strain.planeValue (I).D.mesh.box K α.val ij.1 ij.2 p -
            (I).D.model.strain.planeValue (I).D.mesh.box K α.val ij.2 ij.1 p‖ ^ 2) := by
  let ws : (wave).certificate.witness := ⟨w, pass⟩
  have h := waveOperands_match s a v w
  exact ⟨(wave).waveChecks ws h mesh, (wave).symmetric ws h mesh⟩

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
