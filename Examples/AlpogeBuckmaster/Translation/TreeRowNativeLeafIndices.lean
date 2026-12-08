import Translation.TreeRowNativeLeafMetadata
import Translation.TreeRowNativeDatumData
import Translation.CellReductionPivotMetadata
import Translation.CellReductionNativePivot

namespace AlpogeBuckmaster.Translation.TreeRowNative
open NumericalCertificates Breakdown.CertCell CellCalculus
open Breakdown.CellCert.CellFormula (CellLayout)
open CellCalculusRecord (FiniteLayout Fields)
open TreeRowConditions (ConjugateIndices)
open private datum_eq from Translation.CellCalculusRecordCore
open private layout_eq from Translation.TreeRowNative
open private layoutAt from Translation.TreeRowNativeLeafMetadata
open private metadata_eq from Translation.CellReductionNativePivot
noncomputable section

variable {n k : ℕ} {Q : TensorTy} {shift : RowShift.Layout n}
variable (l : FiniteLayout Q shift k) (w : Tensor Q)

private theorem conjugateIndices_cast {L L' U U' : CellLayout} (h : L = U) (h' : L' = U')
    (a : L.Datum) (b : L'.Datum) :
    ConjugateIndices U U' (cast (congrArg CellLayout.Datum h) a)
      (cast (congrArg CellLayout.Datum h') b) ↔ ConjugateIndices L L' a b := by
  subst U U'
  rfl

private theorem conjugateIndices_metadata (L L' : CellLayout) (a : L.Datum) (b : L'.Datum) :
    ConjugateIndices L L' a b ↔
      ConjugateIndices (CellReductionPivot.metadata L) (CellReductionPivot.metadata L') a b := by
  rcases a with a|a|a|a|a|a|a|a <;> rcases b with b|b|b|b|b|b|b|b <;> rfl

set_option maxHeartbeats 600000 in
private theorem conjugateIndices_layout (u v : Tensor (RowShift.Data shift))
    (K : Fin n) (ι κ : (shift.mesh.cells K).resolved)
    (a : (CellCalculusLayout.layout shift u K ι).Datum)
    (b : (CellCalculusLayout.layout shift u K κ).Datum) :
    ConjugateIndices (CellCalculusLayout.layout shift u K ι) (CellCalculusLayout.layout shift u K κ) a b ↔
      ConjugateIndices (CellCalculusLayout.layout shift v K ι) (CellCalculusLayout.layout shift v K κ)
        (cast (datum_eq shift u v K ι) a) (cast (datum_eq shift u v K κ) b) := by
  let L := CellCalculusLayout.layout shift u K ι
  let L' := CellCalculusLayout.layout shift u K κ
  let U := CellCalculusLayout.layout shift v K ι
  let U' := CellCalculusLayout.layout shift v K κ
  have first : CellReductionPivot.metadata L = CellReductionPivot.metadata U := metadata_eq shift u v K ι
  have second : CellReductionPivot.metadata L' = CellReductionPivot.metadata U' := metadata_eq shift u v K κ
  exact (conjugateIndices_metadata L L' a b).trans
    ((conjugateIndices_cast first second a b).symm.trans
      (conjugateIndices_metadata U U' (cast (datum_eq shift u v K ι) a)
        (cast (datum_eq shift u v K κ) b)).symm)

set_option maxHeartbeats 600000 in
/-- The finite conjugate indices are invariant under the closed-pin datum transport. -/
theorem conjugateIndices_paper (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count) (target source : PaperVar l w D same K)
    (h : ConjugateIndices
      (layoutAt (nativeCell l w D same K) (datumEquiv l w D same K target))
      (layoutAt (nativeCell l w D same K) (datumEquiv l w D same K source))
      (datumEquiv l w D same K target).2 (datumEquiv l w D same K source).2) :
    ConjugateIndices (((l.decodeWithPins w D same).layouts K).layout target.1.1)
      (((l.decodeWithPins w D same).layouts K).layout source.1.1) target.2 source.2 := by
  let i := nativeCell l w D same K
  let e := datumEquiv l w D same K
  let u := l.toLayout.rowData w
  let v : Tensor (RowShift.Data shift) := fun _ => 0
  have geometry (b : PaperVar l w D same K) :
      ((l.decodeWithPins w D same).layouts K).layout b.1.1 =
        CellCalculusLayout.layout shift u i (e b).1.1 :=
    (layout_eq l w D same K b.1.1).trans
      (congrArg (CellCalculusLayout.layout shift u i) (datum_label l w D same K b).symm)
  let b (a : PaperVar l w D same K) := cast (congrArg CellLayout.Datum (geometry a)) a.2
  have kept (a : PaperVar l w D same K) :
      cast (datum_eq shift u v i (e a).1.1) (b a) = (e a).2 := by
    apply eq_of_heq
    exact (cast_heq _ (b a)).trans ((cast_heq _ a.2).trans (datum_data_heq l w D same K a).symm)
  apply (conjugateIndices_cast (geometry target) (geometry source) target.2 source.2).1
  apply (conjugateIndices_layout u v i (e target).1 (e source).1 (b target) (b source)).2
  rw [kept target, kept source]
  exact h

end
end AlpogeBuckmaster.Translation.TreeRowNative
