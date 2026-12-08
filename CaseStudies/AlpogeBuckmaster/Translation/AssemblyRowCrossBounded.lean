import PaperDefinitions

namespace AlpogeBuckmaster.Translation.AssemblyRows
open Breakdown.CertCell Assembly Breakdown.CellCert.CellAnalysis MeasureTheory
noncomputable section

/-- The radial axis has zero area on every cell rectangle. -/
theorem ae_radial_ne_zero (box : CellBox) :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict box.rect), p.1 ≠ 0 := by
  apply ae_restrict_of_ae
  rw [Measure.volume_eq_prod]
  have h : ∀ᵐ r : ℝ ∂volume, r ≠ 0 :=
    ae_iff.mpr (by simp)
  exact (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).ae h

variable {D : CellLayerData k C nE nM}

/-- The rectangle lies in nonnegative height, so the cross test restricts to the
unreflected polynomial branches of the cell model. -/
theorem rowCrossTest_continuousOn {V : Type} (K : Fin D.mesh.count)
    (valid : IsCellBox (D.mesh.box K)) (B : CellBlocks V) (i : Fin B.rowCount)
    (ι : ℤ × ℤ) (j : Fin 12) :
    ContinuousOn (fun p => rowCrossTest D K B i ι p j) (D.mesh.box K).rect := by
  let α := B.rowLabel i - ι
  let box := D.mesh.box K
  let f (p : ℝ × ℝ) := crossTest (fun a => (D.model.velocity.comp K α a).eval box p)
    (fun a => (D.model.vorticity.comp K α a).eval box p)
    (fun a => (rowTestPoly D K B i a).eval box p) j
  have cont : Continuous f := by
    unfold f crossTest pairVec
    split_ifs <;> simp only [CellPoly.eval, CellBox.refR, CellBox.refZ] <;> fun_prop
  apply cont.continuousOn.congr
  intro p hp
  have hz : 0 ≤ p.2 := valid.z_order.1.trans hp.2.1
  unfold rowCrossTest modelVelocity modelVorticity CellVecField.planeValue labelValueAt
  simp only [hz, ite_true, f, box, α]

theorem rowCrossTest_bounded {V : Type} (K : Fin D.mesh.count)
    (valid : IsCellBox (D.mesh.box K)) (B : CellBlocks V) (i : Fin B.rowCount)
    (ι : ℤ × ℤ) (j : Fin 12) :
    ∃ c : ℝ, ∀ p ∈ (D.mesh.box K).rect, ‖rowCrossTest D K B i ι p j‖ ≤ c := by
  have compact : IsCompact (D.mesh.box K).rect := isCompact_Icc.prod isCompact_Icc
  obtain ⟨c, hc⟩ := (compact.image_of_continuousOn
    (rowCrossTest_continuousOn K valid B i ι j).norm).bddAbove
  exact ⟨c, fun p hp => hc ⟨p, hp, rfl⟩⟩

end
end AlpogeBuckmaster.Translation.AssemblyRows
