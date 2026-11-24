import Translation.AssemblyPotentialNativeWaveProgram
import Translation.AssemblyRowFunctionalNativeBandDegree
import Translation.AssemblyRowFunctionalNativeBandViews
import Translation.AssemblyRowFunctionalNativeRowSource
import Translation.InstanceDataReductionNativeInputs

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode ComplexNode
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis Assembly CellCalculus
open AssemblyRows.NativeBand (modelCoefficientTerm modelCoefficientTerm_read tableCoeff)
open AssemblyPotential AssemblyPotential.WaveProgram
open AssemblyCellBlocks.Packed
open TreeCandidate.Program (read read_pipeMaps)
open TreeCandidate.Packed (fieldOffset realMatrix)
open CellReductionCredit (scalarAt ScalarMap)
open private modelDegree from Translation.AssemblyRowFunctionalNativeBandDegree
noncomputable section
set_option hygiene false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2400

variable {n width c e m : ℕ}
variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
local notation "l" => a.cells.forReduction s a.reduction
local notation "cs" => v.assembly
local notation "model" => rowModelInput s a

private def waveGroupMap (K : Fin n) (g : Fin ((cs).couplingCodes K).groups) (i : Fin 6) : ScalarMap P :=
  let atGroup := fieldOffset 0 (AssemblyCouplingPacked.fields ((l).rowCount K)
    (Fintype.card (v.cellPlan.modes K)) ((cs).couplingCodes K).groups (parameters s)) 4
  CellReductionPivot.entry (((cs).coupling K).pipeMaps (realMatrix atGroup)) g i

def InputLayout.waveOperands : Operands P n where
  degree := modelDegree s.model
  strain K ι i j := modelCoefficientTerm s.model model K .strain ι (3*i.val+j.val) (modelDegree s.model K)
  grad K ι i j := modelCoefficientTerm s.model model K .vorticityGrad ι (3*i.val+j.val) (modelDegree s.model K)
  strainLabels K := InstanceModel.labels s.model K .strain
  groups K := ((cs).couplingCodes K).groups
  harmonics K g := AssemblyCouplingPacked.selected (v.cellPlan.cell (l).rowCount K) (((cs).couplingCodes K).groupHarmonics g)
  shift K g := ((cs).couplingCodes K).groupShift g
  group := waveGroupMap s a v

def InputLayout.waveCertificate : Certificate P [R0] :=
  (v.waveOperands s a).certificate

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
