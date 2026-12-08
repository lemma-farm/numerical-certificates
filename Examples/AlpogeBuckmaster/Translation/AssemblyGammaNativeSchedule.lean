import Translation.AssemblyGammaNativeSourceProgram
import Translation.AssemblyGammaNativeKeptProgram
import Translation.AssemblyGammaNativeModeProgram
import Translation.AssemblyGammaNativePinRegions
import Translation.AssemblyGammaNativeRangeInputs

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly
open Breakdown.CellCert.CellAnalysis
open AssemblyCellBlocks AssemblyCellBlocks.Packed AssemblyGamma AssemblyElimination
open CellCalculusRecord (FiniteLayout project)
open CellCalculusRecord.FiniteLayout (basisDegree)
noncomputable section
set_option maxRecDepth 2600
set_option maxHeartbeats 1100000
set_option hygiene false
set_option quotPrecheck false

variable {n width c e m terms : ℕ} {P : TensorTy}
variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
local notation "k" => parameters s
local notation "shift" => (rowLayout s).rowShift
local notation "l" => a.cells.forReduction s a.reduction

variable (pr : NativeProjections P shift k)
variable (radial height : ∀ K : Fin n, Values P (EnergyLeaf.BasisCoefficients (basisDegree shift K)))
variable (query : TreeGaugePhysical.Queries P (l).embeddingCount terms v.tree.keys)

private def rangeSize (K : Fin n) : ℕ :=
  AssemblyGamma.rangeWidth ((l).rowCount K) v.tree.slaved v.tree.gaugeClasses (nativeLabelCount shift K)

def InputLayout.gammaWidth : ℕ :=
  max (k+k) ((Finset.univ : Finset (Fin n)).sup (rangeSize s a v))

private def gammaKeptMap (K : Fin n) :
    Values P (CMat (rangeSize s a v K) (rangeSize s a v K)) :=
  ((nativeInputRange s a v query K).pairMaps
    (nativeKeptRemainder l v.assembly K (radial K) (height K))).pipeMaps
      (keptRestriction ((l).rowCount K) (rangeSize s a v K))

private def sourceRegions (K : Fin n) : List (Region P (NativeCertificate.Tests (v.gammaWidth s a))) :=
  (((shift).mesh.cells K).band.toList).flatMap fun ι =>
    (List.finRange ((l).rowCount K)).flatMap fun i =>
      (List.finRange 12).map fun j => NativeCertificate.vanish (nativeSourceResidual l v.assembly K ι i j)

def InputLayout.gammaRegions : List (Region P (NativeCertificate.Tests (v.gammaWidth s a))) :=
  (((List.finRange n).flatMap fun K =>
    NativeCertificate.weakForm (gammaKeptMap s a v radial height query K) ::
      (sourceRegions s a v K ++ nativeModeRegions l v.assembly pr K)) ++
    v.pinBulkRegions s a (v.gammaWidth s a)) ++ v.pinBandRegions s a (v.gammaWidth s a)

/-- Gamma, kept, band source and pin checks all run on the same finite
parent as the installed row, profile, basis and coupling decoders. -/
def InputLayout.gammaCertificate : Certificate P (NativeCertificate.Tests (v.gammaWidth s a)) :=
  NativeCertificate.certificate (v.gammaRegions s a pr radial height query)

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
