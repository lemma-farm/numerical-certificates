import Translation.InstanceDataReduction
import Translation.CertificateScalarsData
import Translation.CellCalculusRecord
import Translation.AssemblyActuatorModelData
import Translation.AdjointDefectScalars
import Auxiliary.FarFieldValues

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates RealNode ComplexNode
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation
open WeightEnclosure (decodeWeights decodeBoundValues decodeChartBound)
open ShiftEnclosure (packedEntry)
noncomputable section

/-- Views of the common tensor for fields outside the original reduction
prefix. The interior and exterior charges use their existing decoders. -/
structure Sources (s : Reduction.Layout n width c e m) (P : TensorTy) where
  reduction : TensorMap [P] [Reduction.Data s]
  cells : CellCalculusRecord.FiniteLayout P (rowLayout s).rowShift (parameters s)
  exteriorWidth : ℕ
  exterior : FarField.Layout exteriorWidth n c e m
  exteriorData : TensorMap [P] [CVec exteriorWidth]
  actuator : AssemblyRows.ActuatorModelLayout P n (parameters s)
  defectCaps : TensorMap [P] [Vec 2]
  adjointDefects : AdjointDefectScalars.Layout P (parameters s)
  decay : TensorMap [P] [R0]
  formCoercivity : TensorMap [P] [R0]

def Sources.data (a : Sources s P) (w : Tensor P) : Tensor (Reduction.Data s) :=
  PotentialEntry.read a.reduction w

/-- The row view used by the reduction's original decoder. -/
def rowData (s : Reduction.Layout n width c e m) (u : Tensor (Reduction.Data s)) :
    Tensor (RowShift.Data (rowLayout s).rowShift) :=
  RowActuators.rowData (rowLayout s) (LinkedPotentials.rowCandidate s.base.base.base
    (ReductionAdjoint.reductionData s.base (root s u)))

def mesh (s : Reduction.Layout n width c e m) (u : Tensor (Reduction.Data s)) :
    Breakdown.CertCell.CellMesh :=
  RowInstance.decodedMesh (rowLayout s).rowShift (rowData s u)

def rows (s : Reduction.Layout n width c e m) (u : Tensor (Reduction.Data s)) :
    RowValues n (Fintype.card (RowFamily.RowIndex (rowLayout s).rowShift.rows)) :=
  RowFamily.decodeRows (rowLayout s).rowShift.rows (RowShift.rowData (rowLayout s).rowShift (rowData s u))

/-- Read the exact native parameter, reference and shape views. -/
abbrev core (s : Reduction.Layout n width c e m) (u : Tensor (Reduction.Data s)) :=
  ReductionCandidate.core s.base.base.base (ReductionAdjoint.reductionData s.base (root s u))

abbrev shift (s : Reduction.Layout n width c e m) (u : Tensor (Reduction.Data s)) :=
  InstantiationCandidate.shiftTable s.base.base.base (core s u)

abbrev linked (s : Reduction.Layout n width c e m) (u : Tensor (Reduction.Data s)) :=
  ReductionCandidate.links s.base.base.base (ReductionAdjoint.reductionData s.base (root s u))

abbrev shape (s : Reduction.Layout n width c e m) (u : Tensor (Reduction.Data s)) :=
  ReferenceInstantiation.shape s.base.base.base
    (ReductionCandidate.reference s.base.base.base (ReductionAdjoint.reductionData s.base (root s u)))

def offset (s : Reduction.Layout n width c e m) (u : Tensor (Reduction.Data s))
    (O : OffsetExpansionEntry (parameters s)) : OffsetExpansionEntry (parameters s) :=
  AdjointLinks.withAffine (rowLayout s).rowShift.shift
    (LinkedInstantiation.freqTable s.base.base.base (core s u)) (linked s u) O

/-- Interior and exterior values are decoded on the original row mesh.
The static cell layout supplies the charge dictionary, and the queried
walls come from the reduction prefix. -/
def charges (s : Reduction.Layout n width c e m) (a : Sources s P) (w : Tensor P) :
    Option (Fin n) → ModeCharges
  | none => FarField.exteriorCharges a.exterior (PotentialEntry.read a.exteriorData w)
  | some K => (a.cells.charges w).modeCharges K ((mesh s (a.data w)).box K)

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
