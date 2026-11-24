import Translation.AssemblyEntryChecksNativeScalarMaps
import Translation.AssemblyEntryChecksNativeBlockSources

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly
open AssemblyCellBlocks AssemblyCellBlocks.Packed
open CellCalculusRecord (FiniteLayout)
open CellReductionCredit (scalarAt scalarCoord)
open private kappaValues from Auxiliary.AssemblyRowWeights
noncomputable section

variable {shift : RowShift.Layout n} (l : FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    {p : CellPlan n} (v : p.Inputs P l.rowCount k)
local notation "L" => p.axes l w D same
local notation "W" => v.blockTables l w D same
local notation "R" => l.decodeWithPins w D same
local notation "Q" => l.withCharges w D same

/-- The cell-side cap uses the original pair-slack scalar, while the
row-side cost comes from the assembly cell block. -/
def kappaView (K : Fin D.mesh.count) : Values P (Vec 2) :=
  let i : Fin n := K.cast (congrArg CellMesh.count same).symm
  let row := rowKappaView L (packedBlockView l w D same v) K
  let cell := l.kappa.pipeMaps (vectorEntry i)
  TreeGaugePhysical.stackScalars ![row, CellReductionPivot.binary .sub cell row]

private theorem kappa_at {M : CellMesh} (f : CellCalculusRecord.Fields k M)
    (D : CellLayerData k C e m) (same : M = D.mesh) (K : Fin D.mesh.count) :
    (f.toPaper D same).kappaCost K = f.kappaCost (K.cast (congrArg CellMesh.count same).symm) := by
  subst M
  rfl

set_option maxHeartbeats 600000 in
theorem kappaView_eval {T : TreeEntry Q R} (s : Seeds Q R T) (K : Fin D.mesh.count) :
    read (kappaView l w D same v K) w = kappaValues
      ((decodeEntries L W s).assembly.blocks K).rowKappaCost ((R).kappaCost K) := by
  let row := rowKappaView L (packedBlockView l w D same v) K
  let i : Fin n := K.cast (congrArg CellMesh.count same).symm
  let cell := l.kappa.pipeMaps (vectorEntry i)
  have hc : scalarAt cell w = (R).kappaCost K := by
    change read cell w scalarCoord = _
    rw [show cell = l.kappa.pipeMaps (vectorEntry i) from rfl, read_pipeMaps, vectorEntry_eval]
    exact (kappa_at (l.fields w D same) Q same K).symm
  have hr : scalarAt row w = ((decodeEntries L W s).assembly.blocks K).rowKappaCost :=
    rowKappaView_eval L _ (fun J => v.codes (J.cast (congrArg CellMesh.count same).symm)) w K
  funext o
  let j : Fin 2 := o 0
  have eta : vecCoord j = o := by
    funext h
    have eq : h = 0 := Fin.eq_zero h
    subst h
    rfl
  rw [← eta, kappaView, TreeGaugePhysical.stackScalars_read]
  change scalarAt (![row, CellReductionPivot.binary .sub cell row] j) w = _
  have split : j = 0 ∨ j = 1 := by omega
  rcases split with hj | hj
  all_goals rw [hj]
  · exact hr
  · simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, CellReductionPivot.binary_eval,
      CellReductionPivot.Arithmetic.scalar, hc, hr] using
        (show (R).kappaCost K - ((decodeEntries L W s).assembly.blocks K).rowKappaCost =
          kappaValues ((decodeEntries L W s).assembly.blocks K).rowKappaCost ((R).kappaCost K) (vecCoord 1) from rfl)

end
end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
