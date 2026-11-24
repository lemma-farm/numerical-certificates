import Translation.TreeCandidateDatumKeyViews
import Translation.TreeRowNativeDatumData
import Translation.TreeCandidateNativeDatum
import Translation.TreeCandidateProgramTools
import Translation.CellReductionCreditNativeDatum
import Translation.CellReductionCreditScalar

namespace AlpogeBuckmaster.Translation.TreeCandidate.Static
open NumericalCertificates RealNode Breakdown.CertCell CellCalculus
open Breakdown.CellCert.CellAnalysis (CellBox)
open Breakdown.CellCert.CellCoordinates (SkeletonKey keyOf)
open Breakdown.CellCert.CellFormula (CellLayout)
open CellCalculusRecord (FiniteLayout NativeVar)
open TreeRowNative (PaperVar nativeCell datumEquiv datum_label datum_data_heq)
open CellCalculusLayout (sideTag cornerTag face point intervalCoef)
open CellReductionCredit (constant faceBounds faceBounds_eval faceTuple wallTuple)
open private sideField from Translation.TreeRowReasonDictionary
open private layout_eq from Translation.TreeRowNative
open private Endpoints endpoint sideColumn pointColumn from Translation.TreeCandidateDatumKeyViews
noncomputable section
set_option maxHeartbeats 110000

variable {s : RowShift.Layout n}

private theorem endpoint_at (walls : TensorMap [P] Endpoints) (i : Slot Endpoints R0)
    (w : Tensor P) (o : Coord []) :
    Program.read (endpoint walls i) w o = (walls.eval (.cons w .nil)).get i o := by
  unfold Program.read endpoint
  rw [TensorMap.pipeMaps_eval]
  rfl

private theorem sideColumn_at (walls : TensorMap [P] Endpoints) (tag : Fin 4)
    (w : Tensor P) (B : CellBox) (h : walls.eval (.cons w .nil) = wallTuple B)
    (kind mode : ℤ) (component degree : ℕ) (column : KeyColumn) (o : Coord []) :
    let S := face B intervalCoef tag
    Program.read (sideColumn walls tag kind mode component degree column) w o =
      sideField kind mode S.radial S.level S.lo S.hi S.testCoef component degree column.field := by
  have hface : (walls.pipeMaps (faceBounds tag)).eval (.cons w .nil) =
      faceTuple (face B intervalCoef tag) := by
    rw [TensorMap.pipeMaps_eval, h, faceBounds_eval]
  cases column with
  | kind | mode => rfl
  | radial =>
    by_cases htag : tag.val < 2 <;>
      simp [sideColumn, KeyColumn.field, sideField, face, htag] <;> rfl
  | component => exact Int.cast_natCast component
  | degree => exact Int.cast_natCast degree
  | level | lower | upper =>
    rw [sideColumn, endpoint_at, hface]
    rfl

private theorem pointColumn_at (walls : TensorMap [P] Endpoints) (p : Fin 2 × Fin 2)
    (w : Tensor P) (B : CellBox) (h : walls.eval (.cons w .nil) = wallTuple B)
    (kind mode : ℤ) (component : ℕ) (column : KeyColumn) (o : Coord []) :
    Program.read (pointColumn walls p kind mode component column) w o =
      match column with
      | .kind => kind
      | .mode => mode
      | .level => (point B p).2
      | .lower => (point B p).1
      | .component => component
      | _ => 0 := by
  cases column with
  | kind | mode | radial | upper | degree => rfl
  | component => exact Int.cast_natCast component
  | level =>
    rw [pointColumn, endpoint_at, h]
    by_cases hp : p.2 = 0 <;> simp [hp, point, wallTuple, Tuple.get]
  | lower =>
    rw [pointColumn, endpoint_at, h]
    by_cases hp : p.1 = 0 <;> simp [hp, point, wallTuple, Tuple.get]

private def physicalLayout (K : Fin n) (B : CellBox) (ι : ℤ × ℤ) : CellLayout :=
  let M := CellCalculusLayout.mesh s (fun _ => 0)
  let L := CellCalculusLayout.layout s (fun _ => 0) K ι
  let G := CellCalculusLayout.modeLayout { M with box := fun _ => B } s.rows.azimuthOrder K
    (s.mesh.cells K).axis (CellCalculusLayout.cellBases B) intervalCoef ι
  have sides : L.segCount = G.segCount := by
    simp only [L, G, CellCalculusLayout.layout, CellCalculusLayout.modeLayout]
  have pressure : L.presCount = G.presCount := by
    simp only [L, G, CellCalculusLayout.layout, CellCalculusLayout.modeLayout]
  have corners : L.cornerCount = G.cornerCount := by
    simp only [L, G, CellCalculusLayout.layout, CellCalculusLayout.modeLayout]
  -- Only the geometry changes. In particular, the datum type still reads L's indices.
  { L with
    box := G.box
    bases := G.bases
    segment := fun j => G.segment (j.cast sides)
    presSegment := fun j => G.presSegment (j.cast pressure)
    corner := fun j => G.corner (j.cast corners)
    cornerOther := fun j => G.cornerOther (j.cast corners)
    gauge := G.gauge }

set_option linter.constructorNameAsVariable false in
private theorem physicalLayout_eq (u : Tensor (RowShift.Data s)) (K : Fin n) (ι : ℤ × ℤ) :
    physicalLayout (s := s) K ((CellCalculusLayout.mesh s u).box K) ι =
      CellCalculusLayout.layout s u K ι := by
  unfold physicalLayout CellCalculusLayout.layout CellCalculusLayout.modeLayout
  rfl

private def keyOfLayouts (L : H → CellLayout) (b : Σ i, (L i).Datum) : SkeletonKey :=
  keyOf (L b.1) b.2

private theorem keyOf_eq {L L' : CellLayout} (h : L = L') {a : L.Datum} {a' : L'.Datum}
    (same : HEq a a') : keyOf L a = keyOf L' a' := by
  subst L'
  exact congrArg (keyOf L) (eq_of_heq same)

/-- The metadata chooses a native datum and the cell box installs the physical geometry. -/
def nativeDatumKey (K : Fin n) (B : CellBox) (a : NativeVar s K) : SkeletonKey :=
  keyOfLayouts (fun ι : (s.mesh.cells K).resolved => physicalLayout (s := s) K B ι.1) a

private def nativeKeyAt (l : FiniteLayout P s k) (w : Tensor P)
    (a : Σ K : Fin n, NativeVar s K) : SkeletonKey :=
  nativeDatumKey a.1 ((l.toLayout.mesh w).box a.1) a.2

section
set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh CellMesh.decodeMesh
  FiniteLayout.withCharges FiniteLayout.decodeWithPins FiniteLayout.decode CellCalculusRecord.withPinProfiles

set_option linter.constructorNameAsVariable false in
private theorem paperRow_nativeKey (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (K : Fin D.mesh.count) (b : PaperVar l w D same K) :
    TreeGauge.rowKey (D := l.withCharges w D same) (l.decodeWithPins w D same) ⟨K,b⟩ =
      nativeKeyAt l w ⟨nativeCell l w D same K, datumEquiv l w D same K b⟩ := by
  let J := nativeCell l w D same K
  let a := datumEquiv l w D same K b
  let B := (l.toLayout.mesh w).box J
  have geom : ((l.decodeWithPins w D same).layouts K).layout b.1.1 =
      physicalLayout (s := s) J B a.1.1 :=
    (layout_eq l w D same K b.1.1).trans
      ((physicalLayout_eq (l.toLayout.rowData w) J b.1.1).symm.trans
        (congrArg (physicalLayout (s := s) J B) (datum_label l w D same K b).symm))
  let x : (physicalLayout (s := s) J B a.1.1).Datum := a.2
  have sameDatum : HEq b.2 x := (datum_data_heq l w D same K b).symm
  have h := keyOf_eq geom (a := b.2) (a' := x) sameDatum
  exact h

private theorem paperRow_keyEquiv (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (b : TreeGauge.SkeletonRow (l.decodeWithPins w D same)) :
    TreeGauge.rowKey (l.decodeWithPins w D same) b =
      nativeKeyAt l w (paperNativeEquiv l w D same b) := by
  rcases b with ⟨K,b⟩
  have row := paperRow_nativeKey l w D same K b
  have address := paperNativeEquiv_apply l w D same K b
  exact row.trans (congrArg (nativeKeyAt l w) address.symm)

set_option linter.constructorNameAsVariable false in
theorem paperDatum_rowKey (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (K : Fin n) (a : NativeVar s K) :
    TreeGauge.rowKey (D := l.withCharges w D same) (l.decodeWithPins w D same) (paperDatum l w D same K a) =
      nativeDatumKey K ((l.toLayout.mesh w).box K) a := by
  let E := paperNativeEquiv l w D same
  let p : Σ K : Fin n, NativeVar s K := ⟨K,a⟩
  have index : E (paperDatum l w D same K a) = p :=
    (congrArg E (paperNativeEquiv_symm_apply l w D same p).symm).trans (E.apply_symm_apply p)
  have row := paperRow_keyEquiv l w D same (paperDatum l w D same K a)
  have addressed := congrArg (nativeKeyAt l w) index
  change TreeGauge.rowKey (D := l.withCharges w D same) (l.decodeWithPins w D same)
    (paperDatum l w D same K a) = nativeKeyAt l w p
  exact row.trans addressed
end

private theorem datumKeyColumn_native (l : FiniteLayout P s k) (w : Tensor P)
    (K : Fin n) (a : NativeVar s K) (column : KeyColumn) (o : Coord []) :
    Program.read (datumKeyColumn l K a column) w o =
      column.read (nativeDatumKey K ((l.toLayout.mesh w).box K) a) := by
  have walls : (l.toLayout.endpoints K).eval (.cons w .nil) =
      wallTuple ((l.toLayout.mesh w).box K) := l.toLayout.endpoints_eq w K
  rcases a with ⟨ι,d⟩
  rcases d with d | d | d | d | d | d | d | d
  · cases column <;> rfl
  · cases column <;> rfl
  · have h := sideColumn_at (l.toLayout.endpoints K) (sideTag (s.mesh.cells K).axis d.2.1)
      w _ walls 0 d.1 d.2.2.1.val d.2.2.2.val column o
    dsimp only [datumKeyColumn, nativeDatumKey, keyOfLayouts, physicalLayout, CellCalculusLayout.layout,
      CellCalculusLayout.modeLayout, keyOf, Sum.elim, KeyColumn.read, TreeRowReason.KeyField.read]
    dsimp only [sideTag, Fin.cast]
    simpa only [sideTag, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using h
  · have h := sideColumn_at (l.toLayout.endpoints K) (sideTag (s.mesh.cells K).axis d.2.1)
      w _ walls 1 d.1 d.2.2.1.val d.2.2.2.val column o
    dsimp only [datumKeyColumn, nativeDatumKey, keyOfLayouts, physicalLayout, CellCalculusLayout.layout,
      CellCalculusLayout.modeLayout, keyOf, Sum.elim, KeyColumn.read, TreeRowReason.KeyField.read]
    dsimp only [sideTag, Fin.cast]
    simpa only [sideTag, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using h
  · have h := sideColumn_at (l.toLayout.endpoints K) (sideTag (s.mesh.cells K).axis d.2.1)
      w _ walls 2 d.1 0 d.2.2.val column o
    dsimp only [datumKeyColumn, nativeDatumKey, keyOfLayouts, physicalLayout, CellCalculusLayout.layout,
      CellCalculusLayout.modeLayout, keyOf, Sum.elim, KeyColumn.read, TreeRowReason.KeyField.read]
    dsimp only [sideTag, Fin.cast]
    simpa only [sideTag, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using h
  · have agree := pointColumn_at _ (cornerTag (s.mesh.cells K).axis d.2.1)
      w _ walls 3 d.1 d.2.2.val column o
    cases column <;>
      dsimp only [datumKeyColumn, nativeDatumKey, keyOfLayouts, physicalLayout, CellCalculusLayout.layout,
        CellCalculusLayout.modeLayout, keyOf, Sum.elim, KeyColumn.read, KeyColumn.field, TreeRowReason.KeyField.read]
    all_goals dsimp only [cornerTag, Fin.cast]
    all_goals simpa only [cornerTag, Int.cast_ofNat, Int.cast_zero, Nat.cast_zero] using agree
  · have agree := pointColumn_at _ (cornerTag (s.mesh.cells K).axis d)
      w _ walls 4 0 0 column o
    cases column <;>
      dsimp only [datumKeyColumn, nativeDatumKey, keyOfLayouts, physicalLayout, CellCalculusLayout.layout,
        CellCalculusLayout.modeLayout, keyOf, Sum.elim, KeyColumn.read, KeyColumn.field, TreeRowReason.KeyField.read]
    all_goals dsimp only [cornerTag, Fin.cast]
    all_goals simpa only [cornerTag, Int.cast_ofNat, Int.cast_zero, Nat.cast_zero] using agree
  · cases column <;> rfl

theorem datumKeyColumn_at (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (K : Fin n) (a : NativeVar s K) (column : KeyColumn) (o : Coord []) :
    Program.read (datumKeyColumn l K a column) w o =
      column.read (TreeGauge.rowKey (l.decodeWithPins w D same) (paperDatum l w D same K a)) :=
  (datumKeyColumn_native l w K a column o).trans
    (congrArg column.read (paperDatum_rowKey l w D same K a).symm)

private theorem nativeDatumKey_canonical (K : Fin n) (B : CellBox) (a : NativeVar s K) :
    CanonicalKey (nativeDatumKey K B a) := by
  rcases a with ⟨ι,d⟩
  rcases d with d | d | d | d | d | d | d | d <;> first | rfl | trivial

theorem datumKey_canonical (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (K : Fin n) (a : NativeVar s K) :
    CanonicalKey (TreeGauge.rowKey (l.decodeWithPins w D same) (paperDatum l w D same K a)) :=
  (congrArg CanonicalKey (paperDatum_rowKey l w D same K a)).mpr
    (nativeDatumKey_canonical K _ a)

end
end AlpogeBuckmaster.Translation.TreeCandidate.Static
