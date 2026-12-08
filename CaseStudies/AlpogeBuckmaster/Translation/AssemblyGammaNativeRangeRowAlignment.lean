import Translation.AssemblyGammaNativeRangeLink
import Translation.AssemblyCellBlockStatic
import Translation.AssemblyGammaNativeRangePlan
import Translation.AssemblyGammaNativeResiduals

namespace AlpogeBuckmaster.Translation.AssemblyGamma

open NumericalCertificates Breakdown.CertCell CellCalculus
open TreeCandidate.Program AssemblyCellBlocks.Packed
open TreeGaugePhysical (Queries)
open private matrixEta from Translation.AssemblyGammaNativeResiduals
open CellCalculusRecord (FiniteLayout)
open private paperNativeIndex from Translation.AssemblyGammaNativeRangeLink
noncomputable section

variable {shift : RowShift.Layout n} {l : FiniteLayout Q shift k}
variable (cell : Tensor Q) (D : CellLayerData k C e m) (same : l.toLayout.mesh cell = D.mesh)

private theorem sumCasts_eq {A A' B B' C : Type} (a : A = A') (b : B = B') :
    Equiv.sumCongr (Equiv.sumCongr (Equiv.cast a) (Equiv.cast b)) (Equiv.refl C) =
      Equiv.cast (congrArg₂ (fun X Y => (X ⊕ Y) ⊕ C) a b) := by
  subst A'
  subst B'
  apply Equiv.ext
  rintro ((a | b) | c) <;> rfl

private theorem fieldsPaperRow_cast {M : CellMesh} (f : CellCalculusRecord.Fields k M)
    (D : CellLayerData k C e m) (same : M = D.mesh) (K : Fin D.mesh.count) :
    ∃ h, f.paperRow D same K = Equiv.cast h := by
  subst M
  exact ⟨rfl, rfl⟩

set_option maxHeartbeats 1000000 in
theorem nativePaperRow_eq (K : Fin D.mesh.count) :
    nativePaperRow cell D same K = l.paperRow cell D same K := by
  obtain ⟨h, eq⟩ := fieldsPaperRow_cast (l.fields cell D same) (l.withCharges cell D same) same K
  unfold nativePaperRow paperNativeIndex TreeRowNative.datumEquiv FiniteLayout.paperRow
  erw [sumCasts_eq, eq]
  let i := TreeRowNative.nativeCell l cell D same K
  have merge := Equiv.cast_trans h (l.toLayout.cellIndex_eq cell i)
  exact congrArg (fun coord => coord.trans (l.cellRow i)) merge

theorem nativePaperLabel_val (K : Fin D.mesh.count) (ι : D.mesh.resolved K) :
    (nativePaperLabel cell D same K ι).val = (Fintype.equivFin (D.mesh.resolved K) ι).val := by
  cases D with
  | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
      pinValues actuatorValues coercivity formCoercivity pinWeight =>
    change l.toLayout.mesh cell = mesh at same
    subst mesh
    rfl

/-- Translate the inverse assembly row coordinate back to the native range row. -/
theorem nativeAxesRow_cancel {shift : RowShift.Layout n}
    (l : CellCalculusRecord.FiniteLayout P shift k) (plan : AssemblyCellBlocks.Packed.CellPlan n)
    (cell : Tensor P) (D : CellLayerData k C e m) (same : l.toLayout.mesh cell = D.mesh)
    (K : Fin D.mesh.count) (j : Fin ((plan.axes l cell D same).cell K).vars) :
    AssemblyGamma.nativePaperRow (l := l) cell D same K
      (((plan.axes l cell D same).var K).symm j) = j := by
  let row := l.paperRow cell D same K
  change AssemblyGamma.nativePaperRow (l := l) cell D same K (row.symm j) = j
  exact (congrArg (fun e : _ ≃ _ => e (row.symm j))
    (AssemblyGamma.nativePaperRow_eq (l := l) cell D same K)).trans
    (row.apply_symm_apply j)

section

set_option allowUnsafeReducibility true in
attribute [local reducible] FiniteLayout.withCharges TreeCandidate.Program.read CellCalculusRecord.project
  CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh CellMesh.decodeMesh CellPlan.axes CellPlan.cell
  nativeRangeFromPlan

attribute [local irreducible] nativePaperRow AssemblyElimination.rowRangeMatrixWithHead
  nativeRangeOn TreeCandidate.decode TreeRowConditions.decodeRows

set_option maxHeartbeats 650000 in
set_option maxRecDepth 2400 in
/-- Read the tested range matrix in the assembly row coordinates. -/
theorem nativeRange_matrix_eval {sft : RowShift.Layout n}
    {l : CellCalculusRecord.FiniteLayout P sft k}
    (p : TreeCandidate.Static.Plan l) (tree : Values P p.Data) (cell : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh cell = D.mesh) (keys : p.KeyValues)
    (plan : TreeRowNative.Plan p) (sources : TreeRowNative.Sources plan P)
    (query : Queries P l.embeddingCount t p.keys) (axes : CellPlan n)
    (range : (AssemblyGamma.nativeRangeFromPlan p tree cell D same keys plan sources query).Matches cell)
    (K : Fin D.mesh.count) :
    let Q := l.withCharges cell D same
    let R := l.decodeWithPins cell D same
    let L := axes.axes l cell D same
    let decoded := p.realize cell D same keys
    let table := TreeCandidate.Packed.tables decoded (p.codes cell D same keys) (read tree cell)
    let rows := TreeRowConditions.decodeRows decoded table (plan.decode cell D same sources cell keys table)
    let column := AssemblyGamma.nativeRangeColumns p tree cell D same keys K
    let f := AssemblyGamma.nativeRangeOn plan tree query (TreeRowNative.nativeCell l cell D same K)
    read f cell = fun o => AssemblyElimination.rowRangeMatrixWithHead (D := Q) (R := R) rows K
      (AssemblyElimination.finiteHeadUnit (D := Q) (R := R) K)
      ((L.var K).symm (o 0)) (column.symm (o 1)) := by
  intro Q R L decoded table rows column f
  funext o
  let x := (L.var K).symm (o 0)
  let y := column.symm (o 1)
  have point := range K x y
  have index := (congrArg₂ pairCoord (nativeAxesRow_cancel l axes cell D same K (o 0))
    (column.apply_symm_apply (o 1))).trans (matrixEta o)
  exact (congrArg (read f cell) index).symm.trans point

end

end
end AlpogeBuckmaster.Translation.AssemblyGamma
