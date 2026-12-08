import Translation.AssemblyEliminationTopViews
import Translation.AssemblyGammaNativeRangeRowAlignment
import Translation.TreeRowNativeDatumData
import Translation.CellReductionCreditDatumAxes

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates ComplexNode TreeCandidate.Program CellPolynomials AssemblyElimination Matrix
open Breakdown.CertCell CellCalculus CellCalculusRecord Assembly
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open private topWeight cellTopWeight from Translation.AssemblyEliminationTop
open AssemblyGamma (nativePaperRow_eq)
open private nativePaperRow_read paperNativeIndex from Translation.AssemblyGammaNativeRangeLink
open private layout_eq from Translation.TreeRowNative
open CellReductionCredit (DatumAxes layoutAxes)
open private topSlot datumTop nativeTopSlot from Translation.AssemblyEliminationTopViews
noncomputable section

set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 1400000

set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh
  CellCalculusLayout.layout CellCalculusLayout.modeLayout CellMesh.decodeMesh
  FiniteLayout.withCharges FiniteLayout.decodeWithPins FiniteLayout.fields FiniteLayout.decode
  CellCalculusRecord.withPinProfiles CellCalculusRecord.Fields.toPaper
  CellCalculusRecord.Layout.layouts CellCalculusLayout.modeLayouts
private def paperTopSlot (D : CellLayerData k C e m) (R : CellCalculusEntry D) (K : Fin D.mesh.count)
    (d : CellVars D R K) : Option (Label × (ℕ × Bool)) :=
  match d with
  | .inl (.inl ⟨ι,a⟩) => (datumTop ((R.layouts K).layout ι.val) a).map ((ι.val, ·))
  | _ => none

private theorem datumTop_on_eq {L M : CellLayout} (h : L = M) (d : L.Datum) :
    datumTop M (cast (congrArg CellLayout.Datum h) d) = datumTop L d := by
  subst M
  rfl

private theorem datumTop_of_axes {L M : CellLayout}
    (shape : DatumAxes.ofLayout L = DatumAxes.ofLayout M) (d : L.Datum) :
    datumTop L d = datumTop M (cast (congrArg DatumAxes.Datum shape) d) := by
  cases L
  cases M
  have dims := shape
  simp only [DatumAxes.ofLayout, DatumAxes.mk.injEq] at dims
  obtain ⟨modes, degree, side, segments, pressure, corners⟩ := dims
  subst_vars
  rcases d with d | d
  · rcases d with ⟨m, f, g, r, z⟩
    rfl
  · rfl

set_option maxHeartbeats 1200000 in
private theorem topSlot_at {s : RowShift.Layout n} (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)
    (i : Fin (l.rowCount (K.cast (congrArg CellMesh.count same).symm))) :
    let idx : Fin n := K.cast (congrArg CellMesh.count same).symm
    nativeTopSlot l idx ((l.cellRow idx).symm i) =
      paperTopSlot (l.withCharges w D same) (l.decodeWithPins w D same) K
        ((l.paperRow w D same K).symm i) := by
  intro idx
  let a := (l.paperRow w D same K).symm i
  have row := nativePaperRow_read w D same K a
  rw [nativePaperRow_eq w D same K] at row
  change (l.cellRow idx).symm ((l.paperRow w D same K) a) = paperNativeIndex w D same K a at row
  rw [(l.paperRow w D same K).apply_symm_apply i] at row
  change nativeTopSlot l idx ((l.cellRow idx).symm i) =
    paperTopSlot (l.withCharges w D same) (l.decodeWithPins w D same) K a
  rw [row]
  rcases a with (b | port) | pin
  · let b₀ := TreeRowNative.datumEquiv l w D same K b
    let L := ((l.decodeWithPins w D same).layouts K).layout b.1.1
    let live := CellCalculusLayout.layout s (l.toLayout.rowData w) idx b.1.1
    let static := CellCalculusLayout.layout s (fun _ => 0) idx b.1.1
    let native := CellCalculusLayout.layout s (fun _ => 0) idx b₀.1.1
    have label : b₀.1.1 = b.1.1 := TreeRowNative.datum_label l w D same K b
    have liveEq : L = live := layout_eq l w D same K b.1.1
    have staticEq : native = static := congrArg (CellCalculusLayout.layout s (fun _ => 0) idx) label
    have staticLive : DatumAxes.ofLayout static = DatumAxes.ofLayout live :=
      layoutAxes s (fun _ => 0) (l.toLayout.rowData w) idx b.1.1
    let dStatic := cast (congrArg CellLayout.Datum staticEq) b₀.2
    let d := cast (congrArg CellLayout.Datum liveEq) b.2
    have sameDatum : cast (congrArg DatumAxes.Datum staticLive) dStatic = d :=
      eq_of_heq ((cast_heq _ dStatic).trans ((cast_heq _ b₀.2).trans
        ((TreeRowNative.datum_data_heq l w D same K b).trans (cast_heq _ b.2).symm)))
    have slot : datumTop native b₀.2 = datumTop L b.2 :=
      (datumTop_on_eq staticEq b₀.2).symm.trans
        ((datumTop_of_axes staticLive dStatic).trans
          ((congrArg (datumTop live) sameDatum).trans (datumTop_on_eq liveEq b.2)))
    change (datumTop native b₀.2).map (fun q => (b₀.1.1,q)) =
      (datumTop L b.2).map (fun q => (b.1.1,q))
    exact congrArg₂ (fun ι o => o.map (fun q => (ι,q))) label slot
  · rfl
  · rfl

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
