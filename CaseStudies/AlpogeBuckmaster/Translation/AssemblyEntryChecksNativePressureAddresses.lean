import Translation.AssemblyEntryChecksNativeShape
import Translation.AssemblyGammaNativeRangeLink
import Translation.TreeRowNativeDatumData
import Translation.CellReductionNativePivot

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates Breakdown.CertCell
open AssemblyBlindness AssemblyGamma
open CellCalculusRecord (FiniteLayout)
open CellCalculus Assembly
open Breakdown.CellCert.CellFormula (CellLayout)
open private pressureTag pressureTag_eq from Translation.AssemblyEntryChecksNativeShape
open private datumType_eq layout_eq from Translation.TreeRowNative
open private metadata_eq from Translation.CellReductionNativePivot
noncomputable section

variable {s : RowShift.Layout n} (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)

local notation "Q" => l.withCharges w D same
local notation "R" => l.decodeWithPins w D same

private theorem subtypeCast_val {X Y : Type} {p : X → Prop} {q : Y → Prop}
    (e : X = Y) (labels : ∀ x, p x = q (Equiv.cast e x))
    (h : Subtype p = Subtype q) (x : Subtype p) :
    ((Equiv.cast h) x).1 = Equiv.cast e x.1 := by
  subst Y
  have same : p = q := funext labels
  subst q
  rfl

set_option maxHeartbeats 1000000 in
private theorem pressureDatum_cast_datum (K : Fin D.mesh.count) (d : PressureDatum Q R K) :
    ((Equiv.cast (pressureType_eq l w D same K)) d).1 =
      TreeRowNative.datumEquiv l w D same K d.1 := by
  refine subtypeCast_val (datumType_eq l w D same K) ?_ (pressureType_eq l w D same K) d
  intro b
  let J := TreeRowNative.nativeCell l w D same K
  let native := TreeRowNative.datumEquiv l w D same K b
  let L := ((R).layouts K).layout b.1.val
  let U := CellCalculusLayout.layout s (fun _ => 0) J native.1.val
  let shape := CellReductionPivot.metadata
  have label : native.1.val = b.1.val := TreeRowNative.datum_label l w D same K b
  have geometry : shape L = shape U := calc
    _ = shape (CellCalculusLayout.layout s (l.toLayout.rowData w) J b.1.val) :=
      congrArg shape (layout_eq l w D same K b.1.val)
    _ = shape (CellCalculusLayout.layout s (l.toLayout.rowData w) J native.1.val) :=
      congrArg (fun ι => shape (CellCalculusLayout.layout s (l.toLayout.rowData w) J ι)) label.symm
    _ = _ := metadata_eq s (l.toLayout.rowData w) (fun _ => 0) J native.1
  have datum : cast (congrArg CellLayout.Datum geometry) b.2 = native.2 :=
    eq_of_heq ((cast_heq _ b.2).trans (TreeRowNative.datum_data_heq l w D same K b).symm)
  have tagCast (X Y : CellLayout) (h : X = Y) (y : X.Datum) :
      pressureTag (cast (congrArg CellLayout.Datum h) y) = pressureTag y := by
    subst Y
    rfl
  change (isPressureDatum L b.2 = true) = (isPressureDatum U native.2 = true)
  apply congrArg (fun flag => flag = true)
  simp only [pressureTag_eq]
  exact (tagCast _ _ geometry b.2).symm.trans
    (congrArg (fun d : (shape U).Datum => pressureTag d) datum)

/-- Pressure slices use the original static rows in the common cell matrix. -/
theorem nativePressureAddress_at (K : Fin D.mesh.count)
    (i : Fin (Fintype.card (PressureDatum Q R K))) :
    nativePaperRow (l := l) w D same K
      (pressureCoord Q R ((Fintype.equivFin (PressureDatum Q R K)).symm i)) =
      nativePressureAddress l (K.cast (congrArg CellMesh.count same).symm)
        (i.cast (pressure_card l w D same K)) := by
  let d := (Fintype.equivFin (PressureDatum Q R K)).symm i
  change nativePaperRow (l := l) w D same K (.inl (.inl d.1)) = _
  refine (nativePaperRow_datum (l := l) w D same K d.1).trans ?_
  have entry := congrArg Subtype.val (finiteEnumeration_cast (pressureType_eq l w D same K) i)
  change ((Equiv.cast (pressureType_eq l w D same K)) d).1 = _ at entry
  exact congrArg (fun a => l.cellRow (K.cast (congrArg CellMesh.count same).symm) (.inl (.inl a)))
    ((pressureDatum_cast_datum l w D same K d).symm.trans entry)

end
end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
