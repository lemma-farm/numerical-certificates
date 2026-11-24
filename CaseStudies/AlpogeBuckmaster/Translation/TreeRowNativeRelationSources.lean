import Translation.TreeRowNativeRelation
import Translation.CellReductionNativePivot
import Translation.TreeRowNativeDatumData

namespace AlpogeBuckmaster.Translation.CellCalculusRecord
open NumericalCertificates ComplexNode
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open CellReductionPivot TreeCandidate.Program TreeRowNative
open private skeletonRow relationIndex_eq datum_eq from Translation.CellCalculusRecordCore
open private restrictMaps restrict_rows metadata_eq maps_eq from Translation.CellReductionNativePivot
noncomputable section

variable {P : TensorTy} {s : RowShift.Layout n} {k : ℕ}

private abbrev nativeLayout (K : Fin n) (ι : (s.mesh.cells K).resolved) :=
  CellCalculusLayout.layout s (skeletonRow s) K ι

/-- Compile any rectangular relation subtable from the cell's checked basis and face views. -/
def Layout.nativeRelationMatrix (l : Layout P s k) (b : NativePivotBases P s)
    (K : Fin n) (ι : (s.mesh.cells K).resolved) (rel : Fin r → (nativeLayout K ι).RelIndex)
    (datum : Fin c → (nativeLayout K ι).Datum) : Values P (CMat r c) :=
  relationMatrix (restrictMaps (l.pivotPolynomials b (skeletonRow s) K ι)).rows rel datum

attribute [local irreducible] Layout.rowData

private theorem relationMatrix_congr {L M : CellLayout} (same : L = M)
    {a : PolynomialMaps P L} {b : PolynomialMaps P M} (data : a ≍ b)
    {p : Fin r → L.RelIndex} {q : Fin r → M.RelIndex}
    {x : Fin c → L.Datum} {y : Fin c → M.Datum}
    (rows : ∀ i, p i ≍ q i) (cols : ∀ j, x j ≍ y j) :
    relationMatrix a.rows p x = relationMatrix b.rows q y := by
  subst M
  rw [eq_of_heq data, funext fun i => eq_of_heq (rows i), funext fun j => eq_of_heq (cols j)]

private theorem relationMatrix_restrict {L : CellLayout} (a : PolynomialMaps P L)
    (rel : Fin r → L.RelIndex) (datum : Fin c → L.Datum) :
    relationMatrix (restrictMaps a).rows rel datum = relationMatrix a.rows rel datum := by
  rw [relationMatrix_metadata a.rows rel datum, restrict_rows a]

set_option maxHeartbeats 1100000 in
theorem Layout.nativeRelationMatrix_at (l : Layout P s k) (b : NativePivotBases P s)
    (K : Fin n) (ι : (s.mesh.cells K).resolved) (rel : Fin r → (nativeLayout K ι).RelIndex)
    (datum : Fin c → (nativeLayout K ι).Datum) (v : Tensor P)
    (axis : ((l.mesh v).box K).r₁ = 0 ↔ (s.mesh.cells K).axis = true)
    (box : IsCellBox ((l.mesh v).box K))
    (basis :
      let L := CellCalculusLayout.layout s (l.rowData v) K ι
      let p := (l.pivotPolynomials b (l.rowData v) K ι).input v
      CellBasis.Checked p.volume.radial (if L.box.r₁ = 0 then 1 else 0) L.box.r₁ L.box.r₂ ∧
      CellBasis.Checked p.volume.height 0 L.box.z₁ L.box.z₂ ∧
      ∀ f, CellBasis.Checked (p.face f) 0 (L.segment f).lo (L.segment f).hi)
    (i : Fin r) (j : Fin c) :
    read (l.nativeRelationMatrix b K ι rel datum) v (pairCoord i j) =
      (CellCalculusLayout.layout s (l.rowData v) K ι).relationRow
        (cast (relationIndex_eq s (skeletonRow s) (l.rowData v) K ι) (rel i))
        (cast (datum_eq s (skeletonRow s) (l.rowData v) K ι) (datum j)) := by
  let L := CellCalculusLayout.layout s (l.rowData v) K ι
  let a := l.pivotPolynomials b (l.rowData v) K ι
  have face (f : Fin L.segCount) : IsFaceSegment (L.segment f) :=
    CellCalculusLayout.face_valid box CellCalculusLayout.intervalCoef_leading
      (CellCalculusLayout.sideTag (s.mesh.cells K).axis f)
  have valid : (a.input v).Matches :=
    TreeRelationRows.Input.matches_of_checked _ box face rfl (fun _ => rfl) basis.1 basis.2.1 basis.2.2
  let rows : Fin r → L.RelIndex :=
    fun i => cast (relationIndex_eq s (skeletonRow s) (l.rowData v) K ι) (rel i)
  let cols : Fin c → L.Datum :=
    fun j => cast (datum_eq s (skeletonRow s) (l.rowData v) K ι) (datum j)
  have h : l.nativeRelationMatrix b K ι rel datum = relationMatrix a.rows rows cols := by
    apply Eq.trans (relationMatrix_congr
      (metadata_eq s (skeletonRow s) (l.rowData v) K ι)
      (maps_eq l b (skeletonRow s) (l.rowData v) K ι)
      (p := rel) (q := rows) (x := datum) (y := cols)
      (fun _ => (cast_heq _ _).symm) (fun _ => (cast_heq _ _).symm))
    exact relationMatrix_restrict a rows cols
  calc
    _ = read (relationMatrix a.rows rows cols) v (pairCoord i j) :=
      congrArg (fun f => read f v (pairCoord i j)) h
    _ = _ := relationMatrix_at a.rows rows cols v (a.input v)
      (a.rows_match v (l.pivotGeometry b v K ι axis) box face) box face valid i j

open Breakdown.CertCell CellCalculus
open private layout_eq from Translation.TreeRowNative

private theorem relationRow_cast {L M : CellLayout} (h : L = M)
    (r : L.RelIndex) (x : L.Datum) :
    M.relationRow (cast (congrArg CellLayout.RelIndex h) r) (cast (congrArg CellLayout.Datum h) x) =
      L.relationRow r x := by
  subst M
  rfl

set_option maxHeartbeats 750000 in
/-- The same rectangular relation views read the actual closed-pin layout's relation entries. -/
theorem FiniteLayout.nativeRelationMatrix_paper (l : FiniteLayout P s k) (b : NativePivotBases P s)
    (w : Tensor P) (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (K : Fin D.mesh.count) (target : PaperVar l w D same K)
    (rel : Fin r → NativeRel s (nativeCell l w D same K) (datumEquiv l w D same K target))
    (datum : Fin c → (nativeLayout (nativeCell l w D same K) (datumEquiv l w D same K target).1).Datum)
    (axis : ((l.toLayout.mesh w).box (nativeCell l w D same K)).r₁ = 0 ↔
      (s.mesh.cells (nativeCell l w D same K)).axis = true)
    (box : IsCellBox ((l.toLayout.mesh w).box (nativeCell l w D same K)))
    (basis :
      let i := nativeCell l w D same K
      let ι := (datumEquiv l w D same K target).1
      let L := CellCalculusLayout.layout s (l.toLayout.rowData w) i ι
      let p := (l.toLayout.pivotPolynomials b (l.toLayout.rowData w) i ι).input w
      CellBasis.Checked p.volume.radial (if L.box.r₁ = 0 then 1 else 0) L.box.r₁ L.box.r₂ ∧
      CellBasis.Checked p.volume.height 0 L.box.z₁ L.box.z₂ ∧
      ∀ f, CellBasis.Checked (p.face f) 0 (L.segment f).lo (L.segment f).hi)
    (i : Fin r) (j : Fin c) :
    let K' := nativeCell l w D same K
    let a := datumEquiv l w D same K target
    read (l.toLayout.nativeRelationMatrix b K' a.1 rel datum) w (pairCoord i j) =
      (((l.decodeWithPins w D same).layouts K).layout target.1.1).relationRow
        (relationEquiv l w D same K target (rel i))
        ((paperDatumEquiv l w D same K target).symm (datum j)) := by
  let K' := nativeCell l w D same K
  let a := datumEquiv l w D same K target
  let L := ((l.decodeWithPins w D same).layouts K).layout target.1.1
  let M := CellCalculusLayout.layout s (l.toLayout.rowData w) K' a.1.1
  have geometry : L = M := (layout_eq l w D same K target.1.1).trans
    (congrArg (CellCalculusLayout.layout s (l.toLayout.rowData w) K')
      (datum_label l w D same K target).symm)
  let ρ := relationEquiv l w D same K target (rel i)
  let x := (paperDatumEquiv l w D same K target).symm (datum j)
  have hρ : HEq ρ (rel i) := by
    unfold ρ relationEquiv
    exact cast_heq _ _
  have hx : HEq x (datum j) := by
    unfold x paperDatumEquiv
    exact cast_heq _ _
  have relAddress : cast (relationIndex_eq s (skeletonRow s) (l.toLayout.rowData w) K' a.1.1) (rel i) =
      cast (congrArg CellLayout.RelIndex geometry) ρ :=
    eq_of_heq ((cast_heq _ (rel i)).trans (hρ.symm.trans (cast_heq _ ρ).symm))
  have datumAddress : cast (datum_eq s (skeletonRow s) (l.toLayout.rowData w) K' a.1.1) (datum j) =
      cast (congrArg CellLayout.Datum geometry) x :=
    eq_of_heq ((cast_heq _ (datum j)).trans (hx.symm.trans (cast_heq _ x).symm))
  have value := l.toLayout.nativeRelationMatrix_at b K' a.1 rel datum w axis box basis i j
  exact value.trans ((congrArg₂ M.relationRow relAddress datumAddress).trans (relationRow_cast geometry ρ x))


end
end AlpogeBuckmaster.Translation.CellCalculusRecord
