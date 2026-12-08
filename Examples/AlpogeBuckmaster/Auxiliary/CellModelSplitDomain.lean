import PaperDefinitions

namespace AlpogeBuckmaster.Translation.CellModelSplit
open MeasureTheory Set
open Breakdown.CertCell (CellMesh IsCellMesh)
open Breakdown.CertCell.CellCalculus (ownSolid)
open Breakdown.CellCert.CellAnalysis (CellBox cylHeight cylPoint cylRadius)

private theorem cylRadius_cylPoint (r θ z : ℝ) (hr : 0 ≤ r) :
    cylRadius (cylPoint r θ z) = r := by
  have sq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    calc
      _ = r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  norm_num [cylRadius, cylPoint, PiLp.add_apply, PiLp.single_apply, sq, Real.sqrt_sq hr]

private theorem cylHeight_cylPoint (r θ z : ℝ) : cylHeight (cylPoint r θ z) = z := by
  norm_num [cylHeight, cylPoint, PiLp.add_apply, PiLp.single_apply]

private theorem cylPoint_mem_solid_iff (B : CellBox) (r θ z : ℝ) (hr : 0 ≤ r) (hz : 0 ≤ z) :
    cylPoint r θ z ∈ B.solid ↔ (r, z) ∈ B.rect := by
  simp only [CellBox.solid, CellBox.rect, mem_ofPred_eq, mem_prod, mem_Icc, cylRadius_cylPoint r θ z hr,
    cylHeight_cylPoint, abs_of_nonneg hz, and_assoc]

/-- Each valid cell contains full cylindrical orbits over a positive-area set
of plane coordinates, with positive radius and exclusive cell ownership. -/
theorem ownSolid_cylPoint_volume_pos (M : CellMesh) (hM : IsCellMesh M) (K : Fin M.count) :
    0 < volume {p : ℝ × ℝ | 0 < p.1 ∧ ∀ θ : ℝ, cylPoint p.1 θ p.2 ∈ ownSolid M.box K} := by
  let B := M.box K
  let interiorRect := Ioo B.r₁ B.r₂ ×ˢ Ioo B.z₁ B.z₂
  let overlap := ⋃ L : {L : Fin M.count // K ≠ L}, B.rect ∩ (M.box L.1).rect
  have valid := hM.box_valid K
  have interior_pos : 0 < volume interiorRect := by
    dsimp only [interiorRect]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr (sub_pos.mpr valid.r_order.2)).ne'
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr valid.z_order.2)).ne')
  have overlap_null : volume overlap = 0 :=
    measure_iUnion_null fun L => hM.boxes_apart K L.1 L.2
  have exclusive_pos : 0 < volume (interiorRect \ overlap) := by
    rwa [measure_sdiff_null overlap_null]
  apply exclusive_pos.trans_le (measure_mono ?_)
  rintro p ⟨⟨⟨hr₁, hr₂⟩, ⟨hz₁, hz₂⟩⟩, hnot⟩
  have hr : 0 < p.1 := valid.r_order.1.trans_lt hr₁
  have hz : 0 ≤ p.2 := valid.z_order.1.trans hz₁.le
  have hin : p ∈ B.rect := ⟨⟨hr₁.le, hr₂.le⟩, ⟨hz₁.le, hz₂.le⟩⟩
  refine ⟨hr, fun θ => ⟨(cylPoint_mem_solid_iff B p.1 θ p.2 hr.le hz).mpr hin, ?_, ?_⟩⟩
  · rwa [cylRadius_cylPoint p.1 θ p.2 hr.le]
  · intro L hLK hsolid
    exact hnot (mem_iUnion_of_mem ⟨L, hLK.symm⟩
      ⟨hin, (cylPoint_mem_solid_iff (M.box L) p.1 θ p.2 hr.le hz).mp hsolid⟩)

theorem exists_ownSolid_cylPoint (M : CellMesh) (hM : IsCellMesh M) (K : Fin M.count) :
    ∃ p : ℝ × ℝ, 0 < p.1 ∧ ∀ θ : ℝ, cylPoint p.1 θ p.2 ∈ ownSolid M.box K :=
  nonempty_of_measure_ne_zero (ownSolid_cylPoint_volume_pos M hM K).ne'

end AlpogeBuckmaster.Translation.CellModelSplit
