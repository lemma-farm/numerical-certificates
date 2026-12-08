import Translation.AssemblyRowFunctionals
import Translation.RowDerivatives
import Mathlib.Analysis.Calculus.MeanValue

namespace AlpogeBuckmaster.Translation.AssemblyRows
open Breakdown.CertCell Breakdown.CertCell.Assembly Breakdown.CertCell.CellCalculus
open Breakdown.CellCert.CellAnalysis
noncomputable section

private theorem polyContinuous (box : CellBox) (P : CellPoly) : Continuous (P.eval box) := by
  unfold CellPoly.eval CellBox.refR CellBox.refZ
  fun_prop

private theorem radialDiff (box : CellBox) (P : CellPoly) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun r => P.eval box (r, p.2)) p.1 := by
  unfold CellPoly.eval CellBox.refR CellBox.refZ
  fun_prop

private theorem heightDiff (box : CellBox) (P : CellPoly) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun z => P.eval box (p.1, z)) p.2 := by
  unfold CellPoly.eval CellBox.refR CellBox.refZ
  fun_prop

private theorem deriv_conj {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    deriv (fun t => starRingEnd ℂ (f t)) x = starRingEnd ℂ (deriv f x) := by
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  exact (L.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).deriv

private def divergenceAt (box : CellBox) (n : ℤ) (test : Fin 3 → CellPoly) (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) * deriv (fun r => (test 0).eval box (r, p.2)) p.1
    + (test 0).eval box p
    + Complex.I * (n : ℂ) * (test 1).eval box p
    + (p.1 : ℂ) * deriv (fun z => (test 2).eval box (p.1, z)) p.2

private theorem divergenceAt_conj (box : CellBox) (n : ℤ) (ψ φ : Fin 3 → CellPoly)
    (hc : ∀ c p, (ψ c).eval box p = starRingEnd ℂ ((φ c).eval box p)) (p : ℝ × ℝ) :
    divergenceAt box (-n) ψ p = starRingEnd ℂ (divergenceAt box n φ p) := by
  have hr : (fun r => (ψ 0).eval box (r, p.2)) =
      fun r => starRingEnd ℂ ((φ 0).eval box (r, p.2)) := funext fun r => hc 0 (r, p.2)
  have hz : (fun z => (ψ 2).eval box (p.1, z)) =
      fun z => starRingEnd ℂ ((φ 2).eval box (p.1, z)) := funext fun z => hc 2 (p.1, z)
  unfold divergenceAt
  rw [hr, hz, deriv_conj (radialDiff box (φ 0) p), deriv_conj (heightDiff box (φ 2) p), hc 0 p, hc 1 p]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, Int.cast_neg, neg_mul, mul_neg]

private theorem solenoidal_of_divergenceAt (box : CellBox) (n : ℤ) (test : Fin 3 → CellPoly)
    (h : ∀ p, divergenceAt box n test p = 0) : IsTestSolenoidal box (n : ℝ) test := by
  intro p _
  have hr := (hasDerivAt_id p.1).ofReal_comp.fun_mul (radialDiff box (test 0) p).hasDerivAt
  have deriv_r : deriv (fun r : ℝ => (r : ℂ) * (test 0).eval box (r, p.2)) p.1 =
      (test 0).eval box p + (p.1 : ℂ) * deriv (fun r => (test 0).eval box (r, p.2)) p.1 := by
    simpa only [id_eq, Complex.ofReal_one, one_mul] using hr.deriv
  unfold CellBox.radialDeriv CellBox.heightDeriv
  change (deriv (fun r : ℝ => (r : ℂ) * (test 0).eval box (r, p.2)) p.1 + _ + _) = 0
  rw [deriv_r]
  simpa only [divergenceAt, add_comm ((test 0).eval box p), Complex.ofReal_intCast,
    mul_comm (n : ℂ) Complex.I] using h p

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}
variable {A : AssemblyEntry D R}

private theorem tested_divergence_axis (inst : Instance.IsRowInstance D τ)
    (K : Fin D.mesh.count) (ι : ℤ × ℤ) (t : ℕ) (hl : ι ∈ D.mesh.tested K)
    (ht : t < D.rows.testCount K ι) :
    let test := D.rows.testField K ι t
    (∀ p, divergenceAt (D.mesh.box K) (labelAzimuth D.azimuthOrder ι) test p = 0) ∧
      ((D.mesh.box K).IsAxis → ∀ z, (test 0).eval (D.mesh.box K) (0, z) = 0 ∧
        (test 1).eval (D.mesh.box K) (0, z) = 0) := by
  obtain ⟨a, hK, hι, ht', _⟩ := inst.values.rows_complete K ι hl t ht true (fun _ => rfl)
  have div (p) := inst.values.test_solenoidal a p
  have ax (p) := inst.values.test_axis a p
  simp only [RowValues.testValue, hK, ht'] at div ax
  rcases hι with hpos | hneg
  · simp only [hpos] at div ax
    exact ⟨div, fun h z => ax (0, z) h rfl⟩
  · simp only [hneg] at div ax
    have hc := (inst.values.tests_conj K ι hl).2 t ht
    have hφ : ∀ c p, (D.rows.testField K ι t c).eval (D.mesh.box K) p =
        starRingEnd ℂ ((D.rows.testField K (-ι) t c).eval (D.mesh.box K) p) := by
      intro c p
      rw [hc c p]
      exact (Complex.conj_conj _).symm
    refine ⟨?_, ?_⟩
    · intro p
      have dn : labelAzimuth D.azimuthOrder (-ι) = -(labelAzimuth D.azimuthOrder ι) := by
        change (-ι.1) * (D.azimuthOrder : ℤ) = -(ι.1 * (D.azimuthOrder : ℤ))
        rw [neg_mul]
      have he := divergenceAt_conj (D.mesh.box K) (labelAzimuth D.azimuthOrder (-ι))
        (D.rows.testField K ι t) (D.rows.testField K (-ι) t) hφ p
      rw [dn, neg_neg] at he
      rw [he, ← dn]
      exact (congrArg (starRingEnd ℂ) (div p)).trans (map_zero _)
    · intro h z
      rcases ax (0, z) h rfl with ⟨h0, h1⟩
      simp only [hφ 0 (0, z), hφ 1 (0, z), h0, h1, map_zero, and_self]

theorem assemblyTest_solenoidal (inst : Instance.IsRowInstance D τ) (rows : RowConditions D R A)
    (K : Fin D.mesh.count) (i : Fin (A.blocks K).rowCount) :
    IsTestSolenoidal (D.mesh.box K) (labelAzimuth D.azimuthOrder ((A.blocks K).rowLabel i) : ℝ)
      (rowTestPoly D K (A.blocks K) i) :=
  solenoidal_of_divergenceAt _ _ _
    (tested_divergence_axis inst K _ _ (rows.label_tested K i) (rows.test_range K i)).1

private theorem axisPolyBound (box : CellBox) (valid : IsCellBox box) (axis : box.IsAxis)
    (P : CellPoly) (h0 : ∀ z, P.eval box (0, z) = 0) :
    ∃ C : ℝ, ∀ p ∈ box.rect, ‖P.eval box p‖ ≤ C * p.1 := by
  let g : ℝ × ℝ → ℝ := fun p => ‖CellRows.radialDerivative P box p‖
  have hg : Continuous g := by
    unfold g CellRows.radialDerivative CellRows.powerSlope CellBox.refR CellBox.refZ
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact box.rect).bddAbove_image hg.continuousOn
  refine ⟨C, fun p hp => ?_⟩
  change box.r₁ = 0 at axis
  have hfirst : 0 ∈ Set.Icc box.r₁ box.r₂ :=
    ⟨axis.le, by simpa only [axis] using valid.r_order.2.le⟩
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun r => P.eval box (r, p.2)) (fun r _ => radialDiff box P (r, p.2))
    (fun r hr => by
      rw [CellRows.deriv_radial P box (r, p.2)]
      exact hC ⟨(r, p.2), ⟨hr, hp.2⟩, rfl⟩)
    (convex_Icc box.r₁ box.r₂) hfirst hp.1
  simpa only [h0, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg (valid.r_order.1.trans hp.1.1)] using hm

theorem assemblyTest_axisRegular (inst : Instance.IsRowInstance D τ) (rows : RowConditions D R A)
    (K : Fin D.mesh.count) (i : Fin (A.blocks K).rowCount) :
    IsAxisRegularTest (D.mesh.box K) (labelAzimuth D.azimuthOrder ((A.blocks K).rowLabel i) : ℝ)
      (rowTestPoly D K (A.blocks K) i) := by
  classical
  let box := D.mesh.box K
  let test := rowTestPoly D K (A.blocks K) i
  let n : ℝ := labelAzimuth D.azimuthOrder ((A.blocks K).rowLabel i)
  have valid := rows.mesh_valid.box_valid K
  by_cases axis : box.IsAxis
  · have first := rows.mesh_valid.axis_resolved K axis _ (rows.mesh_valid.tested_sub K (rows.label_tested K i))
    have hn : n = 0 := by simp [n, labelAzimuth, first]
    have tr := (tested_divergence_axis inst K _ _ (rows.label_tested K i) (rows.test_range K i)).2 axis
    obtain ⟨C₀, h₀⟩ := axisPolyBound box valid axis (test 0) (fun z => (tr z).1)
    obtain ⟨C₁, h₁⟩ := axisPolyBound box valid axis (test 1) (fun z => (tr z).2)
    let C := max (max C₀ C₁) 0
    refine ⟨C, fun p hp a => ?_⟩
    have hr := valid.r_order.1.trans hp.1.1
    change ‖turnVector n (CellCalculus.testValue box test p) a‖ ≤ C * p.1
    rw [hn]
    fin_cases a
    · simpa [turnVector, CellCalculus.testValue] using
        (h₁ p hp).trans (mul_le_mul_of_nonneg_right ((le_max_right C₀ C₁).trans (le_max_left _ _)) hr)
    · simpa [turnVector, CellCalculus.testValue] using
        (h₀ p hp).trans (mul_le_mul_of_nonneg_right ((le_max_left C₀ C₁).trans (le_max_left _ _)) hr)
    · simpa [turnVector] using mul_nonneg (le_max_right (max C₀ C₁) 0) hr
  · let f (p : ℝ × ℝ) (a : Fin 3) := turnVector n (CellCalculus.testValue box test p) a
    have hf a : Continuous (fun p => f p a) := by
      have hc c := polyContinuous box (test c)
      fin_cases a <;> simp [f, turnVector, CellCalculus.testValue] <;> fun_prop
    let g (p : ℝ × ℝ) := ∑ a : Fin 3, ‖f p a‖
    have hg : Continuous g := continuous_finsetSum _ fun a _ => (hf a).norm
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact box.rect).bddAbove_image hg.continuousOn
    have hpos : 0 < box.r₁ := lt_of_le_of_ne valid.r_order.1 (Ne.symm axis)
    let C := max M 0 / box.r₁
    refine ⟨C, fun p hp a => ?_⟩
    have hsum : ‖f p a‖ ≤ g p := Finset.single_le_sum (fun b _ => norm_nonneg (f p b)) (Finset.mem_univ a)
    have hC : 0 ≤ C := div_nonneg (le_max_right M 0) hpos.le
    calc
      _ ≤ g p := hsum
      _ ≤ M := hM ⟨p, hp, rfl⟩
      _ ≤ C * box.r₁ := by
        rw [show C * box.r₁ = max M 0 from div_mul_cancel₀ _ hpos.ne']
        exact le_max_left _ _
      _ ≤ C * p.1 := mul_le_mul_of_nonneg_left hp.1.1 hC

end
end AlpogeBuckmaster.Translation.AssemblyRows
