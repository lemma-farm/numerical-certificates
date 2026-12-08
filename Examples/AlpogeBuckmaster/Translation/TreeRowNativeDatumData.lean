import Translation.TreeRowNativeAddress

namespace AlpogeBuckmaster.Translation.TreeRowNative
open NumericalCertificates Breakdown.CertCell CellCalculus
open Breakdown.CellCert.CellFormula (CellLayout)
open CellCalculusRecord (FiniteLayout Fields)
open private fieldVar_eq from Translation.TreeRowNativeAddress
open private datum_eq from Translation.CellCalculusRecordCore
open private layout_eq from Translation.TreeRowNative
noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh CellMesh.decodeMesh
  FiniteLayout.withCharges FiniteLayout.decodeWithPins FiniteLayout.decode CellCalculusRecord.withPinProfiles

private theorem paperData_heq {M : CellMesh} (f : Fields k M) (D : CellLayerData k C nE nM)
    (same : M = D.mesh) (K : Fin D.mesh.count) (b : CellVar D.mesh K ((f.toPaper D same).layouts K)) :
    HEq (cast (fieldVar_eq f D same K) b).2 b.2 := by
  subst M
  rfl

private theorem sigma_cast_data {α : Type} {f g : α → Type} (eq : f = g) (x : Sigma f) :
    HEq (cast (congrArg Sigma eq) x).2 x.2 := by
  subst g
  rfl

variable {n k : ℕ} {Q : TensorTy} {shift : RowShift.Layout n}
variable (l : FiniteLayout Q shift k) (w : Tensor Q)

section
set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.Layout.layouts CellCalculusLayout.modeLayouts
  CellCalculusLayout.layout CellCalculusLayout.modeLayout

set_option maxHeartbeats 500000 in
private theorem nativeData_heq (K : Fin n)
    (b : CellVar (l.toLayout.mesh w) K (l.toLayout.layouts w K)) :
    HEq (cast (l.toLayout.cellVar_eq w K) b).2 b.2 := by
  let H := (l.toLayout.mesh w).resolved K
  let f : H → Type := fun ι => (CellCalculusLayout.layout shift (l.toLayout.rowData w) K ι.1).Datum
  let g : H → Type := fun ι => (CellCalculusLayout.layout shift (fun _ => 0) K ι.1).Datum
  have eq : f = g := funext fun ι => datum_eq shift (l.toLayout.rowData w) (fun _ => 0) K ι.1
  let d : Sigma f := b
  have h := sigma_cast_data eq d
  exact h
end

private theorem sigma_data_of_eq {α : Type} {f : α → Type} {a b : Sigma f} (h : a = b) :
    HEq a.2 b.2 := by
  subst b
  rfl

set_option maxHeartbeats 450000 in
/-- Transport of a variable changes only its type and preserves its datum. -/
theorem datum_data_heq (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (K : Fin D.mesh.count) (b : PaperVar l w D same K) :
    HEq (datumEquiv l w D same K b).2 b.2 := by
  let F := l.fields w D same
  let X := l.withCharges w D same
  let i := nativeCell l w D same K
  let c := cast (fieldVar_eq F X same K) b
  have h : cast (l.toLayout.cellVar_eq w i) c = datumEquiv l w D same K b :=
    cast_cast (fieldVar_eq F X same K) (l.toLayout.cellVar_eq w i) b
  exact (sigma_data_of_eq h).symm.trans
    ((nativeData_heq l w i c).trans (paperData_heq F X same K b))


/-- A column on a paper layout has the same datum type in the native finite layout. -/
def paperDatumEquiv (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (K : Fin D.mesh.count) (b : PaperVar l w D same K) :
    (((l.decodeWithPins w D same).layouts K).layout b.1.1).Datum ≃
      (CellCalculusLayout.layout shift (fun _ => 0) (nativeCell l w D same K)
        (datumEquiv l w D same K b).1.1).Datum := by
  apply Equiv.cast
  rw [datum_label l w D same K b, layout_eq l w D same K b.1.1]
  exact datum_eq shift (l.toLayout.rowData w) (fun _ => 0) (nativeCell l w D same K) b.1.1

/-- Replacing a datum on the same resolved label preserves its actual source address. -/
theorem datumEquiv_sameLabel (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (K : Fin D.mesh.count) (b : PaperVar l w D same K)
    (x : (((l.decodeWithPins w D same).layouts K).layout b.1.1).Datum) :
    datumEquiv l w D same K ⟨b.1,x⟩ =
      ⟨(datumEquiv l w D same K b).1, paperDatumEquiv l w D same K b x⟩ := by
  apply Sigma.ext
  · apply Subtype.ext
    exact (datum_label l w D same K ⟨b.1,x⟩).trans (datum_label l w D same K b).symm
  · have h : HEq (paperDatumEquiv l w D same K b x) x := by
      unfold paperDatumEquiv
      exact cast_heq _ x
    exact (datum_data_heq l w D same K ⟨b.1,x⟩).trans h.symm

end
end AlpogeBuckmaster.Translation.TreeRowNative
