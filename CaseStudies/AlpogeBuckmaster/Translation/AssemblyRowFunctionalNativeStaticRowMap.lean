import Translation.AssemblyRowFunctionalNativePackedRowMap
import Translation.AssemblyCellCouplingStatic

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly
open TreeCandidate.Packed (fieldOffset complexMatrix)
open private fields from Translation.AssemblyCellBlockPack
noncomputable section

variable {p : CellPlan n} {vars : Fin n → ℕ} (v : p.Inputs P vars k)

/-- Compile the stored row-map slice before quantifying the parent tensor. -/
def CellPlan.Inputs.rawRowMap (K : Fin n) : Values P (CMat (p.rows K) (vars K)) :=
  let start := ((List.finRange n).take K.val |>.map fun i => (fields (p.cell vars i)).sum).sum
  v.blocks.pipeMaps (complexMatrix (fieldOffset start (fields (p.cell vars K)) 2))

def CellPlan.Inputs.rowMapRegion (K : Fin n)
    (exactRow : Values P (CMat (p.rows K) (vars K))) (range : Values P (CMat (vars K) columns)) :
    Region P (Tests 0) :=
  AssemblyRows.RowMapProgram.check (v.rawRowMap K) exactRow range

variable {shift : RowShift.Layout n} (l : CellCalculusRecord.FiniteLayout P shift k)
    (v' : p.Inputs P l.rowCount k) (w : Tensor P)

theorem CellPlan.Inputs.rawRowMap_eq (D : CellLayerData k C e m)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count) :
    let K' := K.cast (congrArg CellMesh.count same).symm
    let L := p.axes l w D same
    let block := (p.width_axes l w D same).symm ▸ v'.blocks
    v'.rawRowMap K' = AssemblyEntryChecksNative.rowMapView L block K := by
  intro K' L block
  rcases D with ⟨cert, pieces, bounds, given, hess, labels, order, mesh, rows, model, errors,
    charges, pins, actuators, coercivity, form, pinWeight⟩
  change l.toLayout.mesh w = mesh at same
  subst mesh
  rfl

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
