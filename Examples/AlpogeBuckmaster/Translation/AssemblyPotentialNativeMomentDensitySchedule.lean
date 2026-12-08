import Translation.AssemblyPotentialNativeMomentCoefficientSchedule
import Translation.AssemblyPotentialNativeProfilePullbackSchedule
import Translation.AssemblyPotentialNativeModelColumnSchedule
import Translation.AssemblyPotentialNativeLocalStatic
import Translation.AssemblyRowFunctionalNativeRowSource
import Translation.InstanceDataReductionNativeInputs

namespace AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram

open NumericalCertificates RealNode TreeCandidate.Program
open CellCalculusRecord.FiniteLayout (basisDegree)
open InstanceData.Reduction (Layout rowLayout)
open InstanceData.Reduction.Native (Sources InputLayout rowModelInput)
noncomputable section

variable (s : Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
    (radial height : ∀ K : Fin n, Values P (EnergyLeaf.BasisCoefficients (basisDegree (rowLayout s).rowShift K)))

local notation "l" => a.cells.forReduction s a.reduction

/-- Read the kept density polynomials from the installed bases and original
model, leaf and coupling coefficient maps. -/
def nativeDensityOperands : DensityOperands l where
  profileDegree := basisDegree (rowLayout s).rowShift
  couplingDegree := nativeCouplingDegree s
  localDegree := nativeLocalDegree l
  profile K upper ι j x := projectedProfileColumn l v.assembly upper K ι.val j x (radial K) (height K)
  coupling K α i j := nativeModelColumn s a K α i j
  localMatrix K ι i j := nativeLocalColumn l K ι i j

variable (moments : PotentialMomentLayout (a.cells.forReduction s a.reduction) v.assembly)

local notation "operand" => AssemblyPotential.Packed.staticLocalOperands l v.assembly s.model (rowModelInput s a)

def nativeDensityCertificate : Certificate P [R0] :=
  densityCertificate moments (nativeDensityOperands s a v radial height) operand

end
end AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram
