import Certificate.CellCalculusLayout
import Translation.CellCalculusBases
import Translation.CellCalculusLayoutValid
import Translation.CellMesh
import Auxiliary.RowShift

namespace AlpogeBuckmaster.Translation.CellCalculusLayout
open NumericalCertificates Breakdown.CertCell CellCalculus
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
noncomputable section

def rowShiftWitness (s : RowShift.Layout n) (w : (certificate s).witness) :
    (RowShift.certificate s).witness := by
  refine ⟨w.val, fun xs hp => ?_⟩
  have pass := w.property xs hp
  exact ((Region.inter_mem _ _ _ _).1 pass).1

attribute [local irreducible] Region.Mem

theorem positiveDegrees_of_witness (s : RowShift.Layout n) (w : (certificate s).witness) :
    positiveDegrees s := by
  let xs : Tuple Tensor (RowShift.Tests s) := .cons (fun _ => 1) (.cons (fun _ => 0)
    (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0)
      (.cons (fun _ => 0) (.cons (fun _ => 0) .nil)))))))
  have hp : (certificate s).premise.Mem w.val xs := by
    unfold certificate RowShift.certificate Region.Mem
    change (∀ _ : Coord [], (0 : ℝ) < 1) ∧ True
    exact ⟨fun _ => zero_lt_one,trivial⟩
  have h := w.property xs hp
  simp only [certificate, Region.inter_mem] at h
  have pass := h.2
  unfold Region.Mem at pass
  let origin : Coord [] := fun i => Fin.elim0 i
  have pos := pass.1 origin
  change 0 < ((if positiveDegrees s then 1 else 0 : ℤ) : ℝ) at pos
  by_contra h
  simp [h] at pos

def mesh (s : RowShift.Layout n) (w : Tensor (RowShift.Data s)) : CellMesh :=
  CellMesh.decodeMesh s.mesh (RowFamily.meshData s.rows (RowShift.rowData s w))

def layout (s : RowShift.Layout n) (w : Tensor (RowShift.Data s)) (i : Fin n) (ι : ℤ × ℤ) :
    CellLayout :=
  modeLayout (mesh s w) s.rows.azimuthOrder i (s.mesh.cells i).axis
    (cellBases ((mesh s w).box i)) intervalCoef ι

structure Geometry (s : RowShift.Layout n) (w : Tensor (RowShift.Data s)) : Prop where
  axis_modes : ∀ i, ((mesh s w).box i).IsAxis → ∀ ι ∈ (mesh s w).resolved i, ι.1 = 0
  harmonic : ∀ i, ∀ ι ∈ (mesh s w).resolved i,
    IsHarmonicLayout s.rows.azimuthOrder ((mesh s w).box i) (cellBases ((mesh s w).box i)) {ι.1} (layout s w i ι)
  positive : ∀ i, ∀ ι ∈ (mesh s w).resolved i, 1 ≤ (mesh s w).skeletonDeg i ι
  skeletonDeg : ∀ i, ∀ ι ∈ (mesh s w).resolved i, ((layout s w i ι).degSide : ℤ) = (mesh s w).skeletonDeg i ι
  pressure_placed : ∀ i ι, IsPressureSegmentation (layout s w i ι) ∧
    ∀ j, ((layout s w i ι).presSegment j).radial → ((layout s w i ι).presSegment j).level ≠ 0
  gauge_placed : ∀ i ι, (layout s w i ι).gauge.radial →
    (layout s w i ι).gauge.level ≠ 0 ∧ 0 ≤ min (layout s w i ι).gauge.level (layout s w i ι).gauge.other
  plane_matched : ∀ i ι ι', IsPlaneMatched (layout s w i ι) (layout s w i ι')

private theorem axis_eq (s : RowShift.Layout n) (w : (RowShift.certificate s).witness) (i : Fin n) :
    ((mesh s w.val).box i).r₁ = 0 ↔ (s.mesh.cells i).axis = true := by
  let v := RowFamily.meshWitness s.rows (RowShift.rowWitness s w)
  have rule := (CellMesh.cell_of_witness s.mesh v i).2.1
  have eq : ((mesh s w.val).box i).r₁ = CellMesh.readWall v.val (CellMesh.wall i 0) := rfl
  rw [eq]
  cases e : (s.mesh.cells i).axis
  · have pos : 0 < CellMesh.readWall v.val (CellMesh.wall i 0) := by simpa [e] using rule
    simp [pos.ne']
  · simpa [e] using rule

/-- Decode the side tables, corner incidences and bases from the row mesh.
The only additional metadata check requires positive side degree. -/
theorem geometry_of_rowShift (s : RowShift.Layout n) (w : (RowShift.certificate s).witness)
    (degrees : positiveDegrees s) : Geometry s w.val := by
  let M := mesh s w.val
  have hm : IsCellMesh M := RowFamily.mesh_valid s.rows (RowShift.rowWitness s w)
  have axis (i : Fin n) := axis_eq s w i
  have degree (i : Fin n) (ι : ℤ × ℤ) (h : ι ∈ M.resolved i) :
      (Int.toNat (M.skeletonDeg i ι) : ℤ) = M.skeletonDeg i ι :=
    Int.toNat_of_nonneg (le_trans zero_le_one (degrees i ι h))
  refine ⟨hm.axis_resolved,?_,degrees,degree,?_,?_,?_⟩
  · intro i ι h
    have lo : 1 ≤ (M.skeletonDeg i ι).toNat := by
      have hd := degree i ι h
      have hp := degrees i ι h
      change 1 ≤ M.skeletonDeg i ι at hp
      omega
    have hi : (M.skeletonDeg i ι).toNat + 1 ≤ M.volumeDeg i ι := by
      have hd := degree i ι h
      have hp := hm.volumeDeg_ge i ι h
      omega
    exact harmonic_layout M _ i _ _ _ ι (hm.box_valid i) (axis i)
      (cellBases_valid _ (hm.box_valid i)) intervalCoef_leading intervalCoef_orthonormal lo hi
  · intro i ι
    exact pressure_placed M _ i _ _ _ (hm.box_valid i) (axis i) intervalCoef_orthonormal ι
  · intro i ι
    exact gauge_placed M _ i _ _ _ (hm.box_valid i) ι
  · intro i ι ι'
    exact plane_matched M _ i _ _ _ ι ι'

theorem geometry_of_witness (s : RowShift.Layout n) (w : (certificate s).witness) :
    Geometry s w.val :=
  geometry_of_rowShift s (rowShiftWitness s w) (positiveDegrees_of_witness s w)

end
end AlpogeBuckmaster.Translation.CellCalculusLayout
