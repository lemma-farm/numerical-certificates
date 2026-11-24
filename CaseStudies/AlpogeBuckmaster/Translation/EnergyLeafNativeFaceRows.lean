import Translation.EnergyLeafNativeFaceColumn

namespace AlpogeBuckmaster.Translation.EnergyLeaf.FaceRows
open NumericalCertificates RealNode
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open CellCalculusLayout (sideCount sideTag cornerCount cornerTag)
open private datum_eq from Translation.CellCalculusRecordCore
open private datumColumn from Translation.EnergyLeafNativeFaceColumn
noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusLayout.layout CellCalculusLayout.modeLayout
  CellCalculusLayout.mesh CellMesh.decodeMesh CellLayout.Datum

private theorem cornerAt_tag (axis : Bool) (c : Fin (cornerCount axis)) :
    CellCalculusLayout.cornerAt axis (cornerTag axis c) = some c := by
  have h := CellCalculusLayout.cornerTag_allowed (axis := axis) c
  have hnot : ¬(axis = true ∧ (cornerTag axis c).1 = 0) := fun ⟨ha, hc⟩ => h ha hc
  simp only [CellCalculusLayout.cornerAt, ite_eq_right hnot, Option.some.injEq]
  apply Fin.ext
  cases axis
  · change 2*(c.val/2) + c.val%2 = c.val
    omega
  · have hlt : c.val < 2 := c.isLt
    change c.val%2 = c.val
    omega

set_option maxHeartbeats 450000 in
private theorem actualColumn_matches {P : TensorTy} (s : RowShift.Layout n) (K : Fin n) (label : ℤ × ℤ)
    (raw : Tensor (RowShift.Data s)) (p : Tensor P)
    (walls : TensorMap [P] Walls) (tests : TestSource P)
    (x : (CellCalculusLayout.layout s raw K label).Datum)
    (n₀ : (CellCalculusLayout.layout s raw K label).modes)
    (hbox : IsCellBox (CellCalculusLayout.layout s raw K label).box)
    (hw : walls.eval (.cons p .nil) = boxWalls (CellCalculusLayout.layout s raw K label).box)
    (hc : ∀ e d (j : Fin (d+1)), selected (tests e d) p (vecCoord j) =
      (CellCalculusLayout.face (CellCalculusLayout.layout s raw K label).box
        CellCalculusLayout.intervalCoef e).testCoef d j.val) :
    (datumColumn (s.mesh.cells K).axis walls tests x).Matches p
      (CellCalculusLayout.layout s raw K label) x n₀ := by
  let L := CellCalculusLayout.layout s raw K label
  let axis := (s.mesh.cells K).axis
  have mode (m : L.modes) : m = n₀ := by
    apply Subtype.ext
    exact (Finset.mem_singleton.mp m.property).trans (Finset.mem_singleton.mp n₀.property).symm
  have side (f : Fin L.segCount) (e : Fin 4) :
      decide (e = sideTag axis f) = true ↔ f ∈ L.sideSegments e := by
    rw [decide_eq_true_eq]
    change e = sideTag axis f ↔ f ∈ CellCalculusLayout.sideSegments axis e
    refine ⟨?_, fun h => (CellCalculusLayout.segment_tag h).symm⟩
    rintro rfl
    exact CellCalculusLayout.segment_mem axis f
  have test (f : Fin L.segCount) (d : ℕ) :
      (SideTest.onFace walls (sideTag axis f) (tests (sideTag axis f) d)).Matches p
        (L.segment f) d :=
    SideTest.onFace_matches walls (sideTag axis f) _ p L.box hbox hw CellCalculusLayout.intervalCoef
      (hc (sideTag axis f) d)
  rcases x with lv | vv | ⟨m, f, a, d⟩ | ⟨m, f, a, d⟩ | pr | ⟨m, c, a⟩ | stream | extra
  · apply Column.empty_matches <;>
      simp [CellDatum.cornerVelocity, CellDatum.sideGradient, CellDatum.sideVelocity]
  · apply Column.empty_matches <;>
      simp [CellDatum.cornerVelocity, CellDatum.sideGradient, CellDatum.sideVelocity]
  · rw [mode m]
    exact Column.velocityEntry_matches p L n₀ f a d _ (side f) _ (test f d)
  · rw [mode m]
    exact Column.gradientEntry_matches p L n₀ f a d _ (side f) _ (test f d)
  · apply Column.empty_matches <;>
      simp [CellDatum.cornerVelocity, CellDatum.sideGradient, CellDatum.sideVelocity]
  · rw [mode m]
    apply Column.cornerEntry_matches
    intro r z
    change CellCalculusLayout.cornerAt axis (r,z) = some c ↔
      r = (cornerTag axis c).1 ∧ z = (cornerTag axis c).2
    constructor
    · intro h
      exact ⟨congrArg Prod.fst (CellCalculusLayout.cornerAt_some h).symm,
        congrArg Prod.snd (CellCalculusLayout.cornerAt_some h).symm⟩
    · rintro ⟨rfl,rfl⟩
      exact cornerAt_tag axis c
  · apply Column.empty_matches <;>
      simp [CellDatum.cornerVelocity, CellDatum.sideGradient, CellDatum.sideVelocity]
  · apply Column.empty_matches <;>
      simp [CellDatum.cornerVelocity, CellDatum.sideGradient, CellDatum.sideVelocity]

private theorem matches_column_eq {P : TensorTy} {L : CellLayout} {a b : Column P}
    {p : Tensor P} {x : L.Datum} {n : L.modes} (e : a = b)
    (h : b.Matches p L x n) : a.Matches p L x n := by
  subst b
  exact h

section NativeColumn

variable {P : TensorTy} {n : ℕ} (s : RowShift.Layout n) (K : Fin n) (label : ℤ × ℤ)
    (raw : Tensor (RowShift.Data s)) (p : Tensor P)
    (walls : TensorMap [P] Walls) (tests : TestSource P)
    (x : (CellCalculusLayout.layout s (fun _ => 0) K label).Datum)
    (n₀ : (CellCalculusLayout.layout s raw K label).modes)
    (hbox : IsCellBox (CellCalculusLayout.layout s raw K label).box)
    (hw : walls.eval (.cons p .nil) = boxWalls (CellCalculusLayout.layout s raw K label).box)
    (hc : ∀ e d (j : Fin (d+1)), selected (tests e d) p (vecCoord j) =
      (CellCalculusLayout.face (CellCalculusLayout.layout s raw K label).box
        CellCalculusLayout.intervalCoef e).testCoef d j.val)

private theorem nativeColumn_cast :
    nativeColumn s K label walls tests x =
      datumColumn (s.mesh.cells K).axis walls tests (cast (datum_eq s (fun _ => 0) raw K label) x) := by
  let cell := s.mesh.cells K
  let modes : Finset ℤ := {label.1}
  let q := (cell.degree label).1.toNat
  let Q := (cell.degree label).2
  let data := @datumColumn P modes Q q cell.axis walls tests
  let D := CellDatum modes Q q (sideCount cell.axis) (sideCount cell.axis) (cornerCount cell.axis)
  let e : D = D := datum_eq s (fun _ => 0) raw K label
  have casted : cast e (show D from x) = x := cast_eq e x
  exact congrArg data casted.symm

include hbox hw hc

/-- The static column indexes the exact datum in the live native layout.
The supplied programs read the canonical unweighted interval basis, so the
same side polynomial is used for both the moments and the layout proof. -/
theorem nativeColumn_matches :
    (nativeColumn s K label walls tests x).Matches p (CellCalculusLayout.layout s raw K label)
      (cast (datum_eq s (fun _ => 0) raw K label) x) n₀ := by
  let L := CellCalculusLayout.layout s raw K label
  let d := cast (datum_eq s (fun _ => 0) raw K label) x
  exact matches_column_eq (L := L) (p := p) (x := d) (n := n₀)
    (nativeColumn_cast s K label raw walls tests x)
    (actualColumn_matches s K label raw p walls tests d n₀ hbox hw hc)

end NativeColumn

end
end AlpogeBuckmaster.Translation.EnergyLeaf.FaceRows
