import Translation.AssemblyRowFunctionalNativeStaticQuadrature
import Translation.AssemblyGammaNativeRangeInputs

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell Assembly CellCalculus AssemblyCellBlocks.Packed AssemblyRows
open CellCalculusRecord.FiniteLayout (basisDegree)
open TreeGaugePhysical (Queries)
noncomputable section
set_option hygiene false
set_option maxHeartbeats 1600000
set_option maxRecDepth 2400

variable {n width c e m : ℕ} {P : TensorTy}
variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
local notation "l" => CellCalculusRecord.FiniteLayout.forReduction s a.reduction a.cells
local notation "shift" => RowActuators.Layout.rowShift (rowLayout s)
variable (radial height : ∀ K, Values P (EnergyLeaf.BasisCoefficients (basisDegree shift K)))
variable (faceBases : CellCalculusRecord.NativePivotBases P shift) (degree : Fin n → ℕ)
variable (q : Queries P (l).embeddingCount terms v.tree.keys)

def InputLayout.rowMapRegions : List (Region P (TreeCandidate.Program.Tests 0)) :=
  List.ofFn fun K : Fin n =>
    v.assembly.rowMapRegion K (v.rowQuadrature s a radial height faceBases degree K) (AssemblyGamma.nativeInputRange s a v q K)

/-- Validate the actual rectangular row-map slice against the quadrature
program on the common row-range columns. -/
def InputLayout.rowMapCertificate : Certificate P (TreeCandidate.Program.Tests 0) :=
  TreeCandidate.Program.certificate (v.rowMapRegions s a radial height faceBases degree q)

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
