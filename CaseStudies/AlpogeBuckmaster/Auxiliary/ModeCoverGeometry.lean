import Certificate.ModeCoverGeometry
import Translation.CellMesh

namespace AlpogeBuckmaster.Translation.ModeCover

open Breakdown.CertCell Breakdown.CertCell.TailBand Breakdown.CellCert.CellAnalysis
open MeasureTheory NumericalCertificates

noncomputable section

namespace Shape

def region : Shape → ℝ → Set (ℝ × ℝ)
  | .ray, R => planeRayRegion (fun _ => R)
  | .square, R => planeSquareExterior R

def compactRegion (s : Shape) (R : ℝ) (M : Breakdown.CertCell.CellMesh) : Set (ℝ × ℝ) :=
  (M.exterior ∩ halfPlane) \ s.region R

def MeshFits (s : Shape) (R : ℝ) (M : Breakdown.CertCell.CellMesh) : Prop :=
  ∀ i, match s with
    | .ray => (M.box i).r₂ ^ 2 + (M.box i).z₂ ^ 2 ≤ R ^ 2
    | .square => (M.box i).r₂ ≤ R ∧ (M.box i).z₂ ≤ R

theorem region_subset_halfPlane (s : Shape) (R : ℝ) : s.region R ⊆ halfPlane := by
  cases s <;> exact fun _ h => h.1

theorem halfPlane_measurable : MeasurableSet halfPlane :=
  measurableSet_Ioi.prod measurableSet_Ioi

theorem cell_measurable (K : CellBox) : MeasurableSet K.rect :=
  measurableSet_Icc.prod measurableSet_Icc

theorem region_measurable (s : Shape) (R : ℝ) : MeasurableSet (s.region R) := by
  cases s
  · have hp : Continuous planeRadius :=
      (continuous_fst.pow 2 |>.add (continuous_snd.pow 2)).sqrt
    exact halfPlane_measurable.inter (measurableSet_lt measurable_const hp.measurable)
  · exact halfPlane_measurable.inter ((measurableSet_lt measurable_const measurable_fst).union
      (measurableSet_lt measurable_const measurable_snd))

theorem compactRegion_measurable (s : Shape) (R : ℝ) (M : Breakdown.CertCell.CellMesh) :
    MeasurableSet (s.compactRegion R M) := by
  have closed : MeasurableSet Breakdown.CertCell.CellMesh.closedHalfPlane :=
    measurableSet_Ici.prod measurableSet_Ici
  have mesh : MeasurableSet M.region := MeasurableSet.iUnion fun i => cell_measurable (M.box i)
  exact ((closed.diff mesh).inter halfPlane_measurable).diff (s.region_measurable R)

theorem compactRegion_subset (s : Shape) (R : ℝ) (M : Breakdown.CertCell.CellMesh) :
    s.compactRegion R M ⊆ M.exterior ∩ halfPlane :=
  Set.sdiff_subset

theorem compactRegion_subset_square (s : Shape) (R : ℝ) (M : Breakdown.CertCell.CellMesh) :
    s.compactRegion R M ⊆ Set.Icc 0 R ×ˢ Set.Icc 0 R := by
  intro p hp
  have hplane : p ∈ halfPlane := hp.1.2
  have hr : 0 < p.1 := hplane.1
  have hz : 0 < p.2 := hplane.2
  cases s with
  | ray =>
    have hc : planeRadius p ≤ R := not_lt.mp (fun h => hp.2 ⟨hplane, h⟩)
    have radial : p.1 ≤ planeRadius p := by
      calc
        p.1 = Real.sqrt (p.1 ^ 2) := (Real.sqrt_sq hr.le).symm
        _ ≤ planeRadius p := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg p.2))
    have vertical : p.2 ≤ planeRadius p := by
      calc
        p.2 = Real.sqrt (p.2 ^ 2) := (Real.sqrt_sq hz.le).symm
        _ ≤ planeRadius p := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg p.1))
    exact ⟨⟨hr.le, radial.trans hc⟩, ⟨hz.le, vertical.trans hc⟩⟩
  | square =>
    exact ⟨⟨hr.le, not_lt.mp (fun h => hp.2 ⟨hplane, .inl h⟩)⟩,
      ⟨hz.le, not_lt.mp (fun h => hp.2 ⟨hplane, .inr h⟩)⟩⟩

theorem exterior_cover (s : Shape) (R : ℝ) (M : Breakdown.CertCell.CellMesh) :
    M.exterior ∩ halfPlane ⊆ s.region R ∪ s.compactRegion R M := by
  intro p hp
  by_cases hr : p ∈ s.region R
  · exact Or.inl hr
  · exact Or.inr ⟨hp, hr⟩

theorem regions_disjoint (s : Shape) (R : ℝ) (M : Breakdown.CertCell.CellMesh) :
    Disjoint (s.region R) (s.compactRegion R M) :=
  Set.disjoint_left.mpr fun _ hp hc => hc.2 hp

theorem region_subset_exterior {s : Shape} {R : ℝ} {M : Breakdown.CertCell.CellMesh}
    (hf : s.MeshFits R M) (hR : 0 < R) :
    s.region R ⊆ M.exterior ∩ halfPlane := by
  intro p hp
  have hplane : p ∈ halfPlane := s.region_subset_halfPlane R hp
  have hr : 0 < p.1 := hplane.1
  have hz : 0 < p.2 := hplane.2
  refine ⟨⟨⟨hr.le, hz.le⟩, ?_⟩, hplane⟩
  intro hmesh
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmesh
  have hri : p.1 ≤ (M.box i).r₂ := hi.1.2
  have hzi : p.2 ≤ (M.box i).z₂ := hi.2.2
  have hfi := hf i
  cases s with
  | ray =>
    have bound : p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 :=
      (add_le_add (pow_le_pow_left₀ hr.le hri 2) (pow_le_pow_left₀ hz.le hzi 2)).trans hfi
    have radius_le : planeRadius p ≤ R := Real.sqrt_le_iff.mpr ⟨hR.le,bound⟩
    exact (not_lt_of_ge radius_le) hp.2
  | square =>
    exact hp.2.elim (fun h => (not_lt_of_ge (hri.trans hfi.1)) h)
      (fun h => (not_lt_of_ge (hzi.trans hfi.2)) h)

theorem constant_isDirectionRadius {R : ℝ} (hR : 0 < R) :
    IsDirectionRadius (fun _ => R) R R :=
  ⟨measurable_const, hR, fun _ => ⟨le_rfl, le_rfl⟩, fun _ _ _ => rfl⟩

end Shape
end
end AlpogeBuckmaster.Translation.ModeCover
