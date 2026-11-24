import Translation.AssemblyRowFunctionalNativeOwnInputs
import Translation.CellLeafBasisCandidate
import Translation.AssemblyRowFunctionalNativeFacesPacked
import Translation.AssemblyRowFunctionalNativeCoupling
import Translation.AssemblyRowFunctionalNativeActuatorColumn
import Translation.AssemblyRowFunctionalNativeStaticRowMap
import Translation.AssemblyRowFunctionalNativeStack
import Translation.AssemblyRowFunctionalNativeCrossView

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell Assembly CellCalculus CellCalculusRecord
open AssemblyRows AssemblyRows.NativeBand AssemblyCellBlocks.Packed
open CellReductionCredit (constant)
open private skeletonRow from Translation.CellCalculusRecordCore
open private wallEndpoint from Translation.CellCalculusRecord
noncomputable section
set_option hygiene false
set_option maxHeartbeats 1600000
set_option maxRecDepth 2400

variable {n width c e m : ℕ} {P : TensorTy}
variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
variable (radial height : ∀ K, Values P (EnergyLeaf.BasisCoefficients
  (FiniteLayout.basisDegree (rowLayout s).rowShift K)))
variable (faceBases : NativePivotBases P (rowLayout s).rowShift) (degree : Fin n → ℕ)

local notation "shift" => RowActuators.Layout.rowShift (rowLayout s)
local notation "l" => CellCalculusRecord.FiniteLayout.forReduction s a.reduction a.cells

private def quadratureDatum (K : Fin n) (i : Fin (v.cellPlan.rows K))
    (b : CellCalculusRecord.NativeVar shift K) : RowComplexMap P :=
  let label := v.rowCodeLabel s a K i
  let test := rowTestView (shift).rows (rowFamilyInput s a) K label (v.rowCodeTest s a K i)
  let volume := OwnVolumeViews.fromWalls ((l).toLayout.endpoints K) (radial K) (height K)
  let ι := b.1
  let d := b.2
  let L := CellCalculusLayout.layout shift (skeletonRow shift) K ι.1
  let cross := couplingColumnView L volume (v.crossColumnMap s a degree K i ι.1) d
  if ι.1 = label then
    let face := packedOwnFaceViews (l).toLayout faceBases K ι
    let own := nativeOwnRowVector volume face test
      (constant (labelAzimuth ProfileKey.azimuthOrder ι.1))
      (rowFrequencyView s a (labelTime ι.1)) d
    rowAddMap own cross
  else cross

private def quadratureOperand (K : Fin n) (i : Fin (v.cellPlan.rows K))
    (q : CellCalculusRecord.Native shift (l).ports (parameters s) K) : RowComplexMap P :=
  match q with
  | .inl (.inl b) => quadratureDatum s a v radial height faceBases degree K i b
  | .inr (.inl actuator) =>
    let label := v.rowCodeLabel s a K i
    let test := rowTestView (shift).rows (rowFamilyInput s a) K label (v.rowCodeTest s a K i)
    let wall : Fin 4 → Values P R0 := fun f => (l).toLayout.walls.pipeMaps (wallEndpoint K f)
    actuatorColumnView (actuatorView a.actuator K label actuator) test wall
  | _ => rowRealMap (constant 0)

private def quadratureEntry (K : Fin n) (i : Fin (v.cellPlan.rows K)) (j : Fin ((l).rowCount K)) :
    RowComplexMap P :=
  quadratureOperand s a v radial height faceBases degree K i (((l).cellRow K).symm j)

/-- Compile finite row entries in the same order as the signed cell layout.
The polynomial and geometry coefficients are projected from the common input. -/
def InputLayout.rowQuadrature (K : Fin n) :
    Values P (CMat (v.cellPlan.rows K) ((l).rowCount K)) :=
  RowMapProgram.stack fun i j =>
    let x := quadratureEntry s a v radial height faceBases degree K i j
    (rowComponentMap false x, rowComponentMap true x)


end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
