import Translation.TreeGaugeNativePaper
import Translation.TreeGaugeNativeDictionary

namespace AlpogeBuckmaster.Translation.TreeGaugePhysical
open NumericalCertificates RealNode Breakdown.CertCell
open Breakdown.CellCert.CellCoordinates (SkeletonKey keyOf)
open Breakdown.CellCert.CellFormula (CellDatum FaceSegment)
open TreeCandidate TreeCandidate.Static TreeCandidate.Program
open CellCalculusRecord (FiniteLayout NativeVar)
open CellCalculusLayout (sideTag cornerTag face point)
open TreeGauge (geometryData rowKey pressureZero)
open private keyOfLayouts physicalLayout from Translation.TreeCandidateDatumKeyCode
open private nativeGeometry incidenceQueries coverQueries incAddress coverAddress from Translation.TreeGaugeNativeLayout
open private reads guard_pass checks basicChecks codeOK from Translation.TreeCandidateGaugeProgram
noncomputable section

variable {shift : RowShift.Layout n} {l : FiniteLayout P shift k}
  {p : Static.Plan l} {q : KeyTable P shift p.keys} (a : NativeLayout p q)

section
variable (w : Tensor P) (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)

private theorem nativeGeometry_walls (K : Fin n) (v : NativeVar shift K) :
    (nativeGeometry (l := l) K v).wallAgreement w ((l.toLayout.mesh w).box K) := by
  rcases v with ⟨ι,d⟩
  rcases d with d | d | d | d | d | d | d | d <;>
    first | exact trivial | exact l.toLayout.endpoints_eq w K

private theorem cornerGeometry_eq (i : Fin 2) (x y : ℝ) (strict : Bool) :
    (strict, if decide (i ≠ 0) then y else x) = (strict, if i = 0 then x else y) := by
  by_cases h : i = 0 <;> simp [h]

private theorem physicalSegments (K : Fin n) (label : ℤ × ℤ)
    (B : Breakdown.CellCert.CellAnalysis.CellBox)
    (f : Fin (CellCalculusLayout.sideCount (shift.mesh.cells K).axis)) :
    let L := physicalLayout (s := shift) K B label
    let F := face B CellCalculusLayout.intervalCoef (sideTag (shift.mesh.cells K).axis f)
    L.segment f = F ∧ L.presSegment f = F :=
  ⟨rfl, rfl⟩

private theorem sideGeometry_eq (walls : TensorMap [P] [R0,R0,R0,R0]) (tag : Fin 4)
    (B : Breakdown.CellCert.CellAnalysis.CellBox) (f : FaceSegment)
    (h : f = face B CellCalculusLayout.intervalCoef tag) :
    (GeometrySource.side walls tag).geometry B =
      if f.radial then (true, f.level) else (false, f.lo) := by
  subst f
  rfl

private theorem nativeVelocity_geometry (K : Fin n) (ι : (shift.mesh.cells K).resolved)
    (B : Breakdown.CellCert.CellAnalysis.CellBox)
    (d : ({ι.val.1} : Finset ℤ) × Fin (CellCalculusLayout.sideCount (shift.mesh.cells K).axis) × Fin 3 × Fin (((shift.mesh.cells K).degree ι.val).1.toNat + 2)) :
    let v : NativeVar shift K := ⟨ι, .inr (.inr (.inl d))⟩
    (nativeGeometry (l := l) K v).geometry B = geometryData (nativeDatumKey K B v) :=
  sideGeometry_eq (l.toLayout.endpoints K) (sideTag (shift.mesh.cells K).axis d.2.1) B
    ((physicalLayout (s := shift) K B ι.val).segment d.2.1) (physicalSegments K ι.val B d.2.1).1

private theorem nativeGradient_geometry (K : Fin n) (ι : (shift.mesh.cells K).resolved)
    (B : Breakdown.CellCert.CellAnalysis.CellBox)
    (d : ({ι.val.1} : Finset ℤ) × Fin (CellCalculusLayout.sideCount (shift.mesh.cells K).axis) × Fin 3 × Fin (((shift.mesh.cells K).degree ι.val).1.toNat + 1)) :
    let v : NativeVar shift K := ⟨ι, .inr (.inr (.inr (.inl d)))⟩
    (nativeGeometry (l := l) K v).geometry B = geometryData (nativeDatumKey K B v) :=
  sideGeometry_eq (l.toLayout.endpoints K) (sideTag (shift.mesh.cells K).axis d.2.1) B
    ((physicalLayout (s := shift) K B ι.val).segment d.2.1) (physicalSegments K ι.val B d.2.1).1

private theorem nativePressure_geometry (K : Fin n) (ι : (shift.mesh.cells K).resolved)
    (B : Breakdown.CellCert.CellAnalysis.CellBox)
    (d : ({ι.val.1} : Finset ℤ) × Fin (CellCalculusLayout.sideCount (shift.mesh.cells K).axis) × Fin ((shift.mesh.cells K).degree ι.val).1.toNat) :
    let v : NativeVar shift K := ⟨ι, .inr (.inr (.inr (.inr (.inl d))))⟩
    (nativeGeometry (l := l) K v).geometry B = geometryData (nativeDatumKey K B v) :=
  sideGeometry_eq (l.toLayout.endpoints K) (sideTag (shift.mesh.cells K).axis d.2.1) B
    ((physicalLayout (s := shift) K B ι.val).presSegment d.2.1) (physicalSegments K ι.val B d.2.1).2

private theorem nativeCorner_geometry (K : Fin n) (ι : (shift.mesh.cells K).resolved)
    (B : Breakdown.CellCert.CellAnalysis.CellBox)
    (d : ({ι.val.1} : Finset ℤ) × Fin (CellCalculusLayout.cornerCount (shift.mesh.cells K).axis) × Fin 3) :
    let v : NativeVar shift K := ⟨ι, .inr (.inr (.inr (.inr (.inr (.inl d)))))⟩
    (nativeGeometry (l := l) K v).geometry B = geometryData (nativeDatumKey K B v) :=
  cornerGeometry_eq (cornerTag (shift.mesh.cells K).axis d.2.1).1 B.r₁ B.r₂ true

private theorem nativeStream_geometry (K : Fin n) (ι : (shift.mesh.cells K).resolved)
    (B : Breakdown.CellCert.CellAnalysis.CellBox)
    (d : Fin (CellCalculusLayout.cornerCount (shift.mesh.cells K).axis)) :
    let v : NativeVar shift K := ⟨ι, .inr (.inr (.inr (.inr (.inr (.inr (.inl d))))))⟩
    (nativeGeometry (l := l) K v).geometry B = geometryData (nativeDatumKey K B v) :=
  cornerGeometry_eq (cornerTag (shift.mesh.cells K).axis d).1 B.r₁ B.r₂ false

set_option maxHeartbeats 150000 in
private theorem nativeGeometry_nativeKey (K : Fin n) (v : NativeVar shift K)
    (B : Breakdown.CellCert.CellAnalysis.CellBox) :
    (nativeGeometry (l := l) K v).geometry B = geometryData (nativeDatumKey K B v) := by
  rcases v with ⟨ι,d⟩
  let cell := shift.mesh.cells K
  let side := CellCalculusLayout.sideCount cell.axis
  let corner := CellCalculusLayout.cornerCount cell.axis
  change CellDatum {ι.val.1} (cell.degree ι.val).2
    (cell.degree ι.val).1.toNat side side corner at d
  rcases d with d | d | d | d | d | d | d | d
  · rfl
  · rfl
  · exact nativeVelocity_geometry (l := l) K ι B d
  · exact nativeGradient_geometry (l := l) K ι B d
  · exact nativePressure_geometry (l := l) K ι B d
  · exact nativeCorner_geometry (l := l) K ι B d
  · exact nativeStream_geometry (l := l) K ι B d
  · rfl

private theorem nativeGeometry_key (K : Fin n) (v : NativeVar shift K) :
    (nativeGeometry (l := l) K v).geometry ((l.toLayout.mesh w).box K) =
      geometryData (rowKey (D := l.withCharges w D same) (l.decodeWithPins w D same)
        (paperDatum l w D same K v)) :=
  (nativeGeometry_nativeKey (l := l) K v _).trans
    (congrArg geometryData (paperDatum_rowKey l w D same K v).symm)

set_option maxHeartbeats 800000 in
theorem NativeLayout.geometry_links (tree : Values P p.Data) (ε : ℝ) :
    let G := a.asPaper w D same tree
    let R := l.decodeWithPins w D same
    (reads w (.cons G.geometryStrict (.cons G.geometryCoordinate .nil))).append (.cons (fun _ => ε) .nil) =
      TreeGauge.geometryTests (rowKey R ∘ G.skeletonRow.symm) ε := by
  cases D with
  | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
      pinValues actuatorValues coercivity formCoercivity pinWeight =>
    dsimp at same
    subst mesh
    let D : CellLayerData k C e m :=
      ⟨cert, pieces, bounds, given, givenHess, givenLabels, azimuthOrder, l.toLayout.mesh w,
        rows, model, modelErrors, charges, pinValues, actuatorValues, coercivity, formCoercivity, pinWeight⟩
    let same : l.toLayout.mesh w = D.mesh := rfl
    intro G R
    let src := fun i => let b := a.skeletonRow.symm i; nativeGeometry (l := l) b.1 b.2
    let B := fun i => (l.toLayout.mesh w).box (a.skeletonRow.symm i).1
    have target (i : Fin a.skeletonRows) :
        G.skeletonRow.symm i = paperDatum l w D same (a.skeletonRow.symm i).1 (a.skeletonRow.symm i).2 := by
      exact paperNativeEquiv_symm_apply l w D same (a.skeletonRow.symm i)
    have source := geometry_views G src w B
      (fun i => nativeGeometry_walls (l := l) w (a.skeletonRow.symm i).1 (a.skeletonRow.symm i).2)
      (fun i => (nativeGeometry_key (l := l) w D same (a.skeletonRow.symm i).1 (a.skeletonRow.symm i).2).trans
        (congrArg (fun x => geometryData (rowKey R x)) (target i).symm)) ε
    exact source

end

section
variable (tree : Values P p.Data) (v : (a.withDictionary tree).witness)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh v.val = D.mesh)

set_option maxHeartbeats 800000 in
theorem NativeLayout.incidence_links (ε : ℝ) :
    let G := a.asPaper v.val D same tree
    (reads v.val (.cons G.incidenceDirection (.cons G.incidenceWeight (.cons G.incidence .nil)))).append
      (.cons (fun _ => ε) .nil) = TreeGauge.gaugeIncidenceArgs (TreeCandidateGaugeProgram.treeAt G v.val).gauge ε := by
  cases D with
  | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
      pinValues actuatorValues coercivity formCoercivity pinWeight =>
    dsimp at same
    subst mesh
    let D : CellLayerData k C e m :=
      ⟨cert, pieces, bounds, given, givenHess, givenLabels, azimuthOrder, l.toLayout.mesh v.val,
        rows, model, modelErrors, charges, pinValues, actuatorValues, coercivity, formCoercivity, pinWeight⟩
    let same : l.toLayout.mesh v.val = D.mesh := rfl
    intro G
    let u := a.geometryWitness tree v
    let h := a.gaugeWitness tree u D same
    let inc := incidenceQueries a (datumKeyColumn l) tree
    let cover := coverQueries a (datumKeyColumn l) tree
    let keys := q.values l v.val p D same
    let s := p.realize v.val D same keys
    let c := p.codes v.val D same keys
    have code : codeOK s c = true := by
      apply guard_pass G h (codeOK s c)
      unfold checks basicChecks
      exact List.mem_append_left _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have valid := of_decide_eq_true (Bool.and_eq_true_iff.mp code).1
    have pressure (i : Fin p.gaugeClasses) : pressureZero (keys.dictionary (p.gauge.deleted i)) = true :=
      (valid i).2.2.2.2.2
    have matched := a.basis.queries_match l tree (incAddress (p := p)) v.val D same
      (a.pressure_pass tree u)
    exact incidence_views G inc cover v.val (a.dictionary_unique tree v D same) matched (fun _ => rfl) pressure ε

private theorem paperDatum_label (K : Fin n) (b : NativeVar shift K) :
    TreeGauge.rowLabel (l.decodeWithPins v.val D same) (paperDatum l v.val D same K b) = b.1.1 := by
  let R := l.decodeWithPins v.val D same
  let e := paperNativeEquiv l v.val D same
  let x := e.symm ⟨K,b⟩
  have address :
      (⟨TreeRowNative.nativeCell l v.val D same x.1, TreeRowNative.datumEquiv l v.val D same x.1 x.2⟩ :
        Σ K, NativeVar shift K) = ⟨K,b⟩ :=
    (paperNativeEquiv_apply l v.val D same x.1 x.2).symm.trans (e.apply_symm_apply ⟨K,b⟩)
  calc
    _ = TreeGauge.rowLabel R x :=
      congrArg (TreeGauge.rowLabel R) (paperNativeEquiv_symm_apply l v.val D same ⟨K,b⟩).symm
    _ = (TreeRowNative.datumEquiv l v.val D same x.1 x.2).1.1 :=
      (TreeRowNative.datum_label l v.val D same x.1 x.2).symm
    _ = b.1.1 := congrArg (fun a : Σ K, NativeVar shift K => a.2.1.1) address

set_option maxHeartbeats 950000 in
theorem NativeLayout.cover_links (ε : ℝ) :
    let G := a.asPaper v.val D same tree
    (reads v.val (.cons G.coverDirection (.cons G.coverMoment .nil))).append (.cons (fun _ => ε) .nil) =
      TreeGauge.gaugeCoverArgs (TreeCandidateGaugeProgram.treeAt G v.val).gauge G.pressureRow ε := by
  cases D with
  | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
      pinValues actuatorValues coercivity formCoercivity pinWeight =>
    dsimp at same
    subst mesh
    let D : CellLayerData k C e m :=
      ⟨cert, pieces, bounds, given, givenHess, givenLabels, azimuthOrder, l.toLayout.mesh v.val,
        rows, model, modelErrors, charges, pinValues, actuatorValues, coercivity, formCoercivity, pinWeight⟩
    let same : l.toLayout.mesh v.val = D.mesh := rfl
    intro G
    let u := a.geometryWitness tree v
    let inc := incidenceQueries a (datumKeyColumn l) tree
    let cover := coverQueries a (datumKeyColumn l) tree
    let R := l.decodeWithPins v.val D same
    have datum (i : Fin a.pressureRows) :
        let b := (a.pressureRow.symm i).val
        (G.pressureRow.symm i).val = paperDatum l v.val D same b.1 b.2 := by
      exact paperNativeEquiv_symm_apply l v.val D same (a.pressureRow.symm i).val
    have key (i : Fin a.pressureRows) :
        let b := (a.pressureRow.symm i).val
        addressKey (fun j => (q.dictionary j).read l v.val D same) (cover.address i) =
          TreeGauge.rowKey R (G.pressureRow.symm i).val := by
      intro b
      rw [datum i]
      exact a.dictionary_key tree v D same b.1 b.2
    have label (i : Fin a.pressureRows) :
        (cover.address i).1 = TreeGauge.rowLabel R (G.pressureRow.symm i).val := by
      rw [datum i]
      exact (paperDatum_label a tree v D same _ _).symm
    have matched := a.basis.queries_match l tree (coverAddress a) v.val D same (a.pressure_pass tree u)
    exact cover_views G inc cover v.val (a.dictionary_unique tree v D same) matched label key ε

end

end
end AlpogeBuckmaster.Translation.TreeGaugePhysical
