import Translation.AssemblyPotentialNativeProfileChecks
import Translation.AssemblyPotentialWaves

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open Breakdown Breakdown.CertCell Assembly CellCalculus
open Breakdown.CellCert.CellAnalysis
open AssemblyGamma
open AssemblyRows (WeakMargins StrictMargins)
open private memberMargin from Translation.AssemblyRowFunctionalBudgets
noncomputable section

private theorem reference_abs_le {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    |(2*x-a-b)/(b-a)| ≤ 1 := by
  have h := sub_pos.mpr hab
  refine abs_le.mpr ⟨(le_div_iff₀ h).mpr ?_, (div_le_iff₀ h).mpr ?_⟩
  · linarith [hx.1]
  · linarith [hx.2]

/-- The `ℓ¹` coefficient norm is an upper bound on the reference square. -/
def cellPolyBound (f : CellPoly) : ℝ :=
  ∑ i, ∑ j, ‖f.coef i j‖

theorem cellPolyBound_sound (box : CellBox) (valid : IsCellBox box) (f : CellPoly)
    (p : ℝ × ℝ) (hp : p ∈ box.rect) : ‖f.eval box p‖ ≤ cellPolyBound f := by
  have hr : ‖(box.refR p.1 : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact reference_abs_le valid.r_order.2 hp.1
  have hz : ‖(box.refZ p.2 : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact reference_abs_le valid.z_order.2 hp.2
  unfold CellPoly.eval cellPolyBound
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  have br : ‖(box.refR p.1 : ℂ)‖^i.val ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) hr i.val
  have bz : ‖(box.refZ p.2 : ℂ)‖^j.val ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) hz j.val
  calc
    _ ≤ ‖f.coef i j‖ * 1 * 1 := by
      gcongr
    _ = _ := by simp

private theorem phase_norm (m : ℕ) (n : ℤ) (θ : ℝ) :
    ‖Bridge.azimuthPhase m n θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem matrix_bound {I J : Type} [Fintype I] [Fintype J]
    (A : I → J → ℂ) (b : I → J → ℝ) (hb : ∀ i j, ‖A i j‖ ≤ b i j) (u : J → ℂ) :
    cnormSq (fun i => ∑ j, A i j * u j) ≤ (∑ i, ∑ j, (b i j)^2) * cnormSq u := by
  unfold cnormSq
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hsum : ‖∑ j, A i j * u j‖ ≤ ∑ j, b i j * ‖u j‖ := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb i j) (norm_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (b i) (fun j => ‖u j‖))

private theorem planeValue_on_rect {count : ℕ} (F : CellMatField count)
    (box : Fin count → CellBox) (K : Fin count) (valid : IsCellBox (box K))
    (α : ℤ × ℤ) (i j : Fin 3) (p : ℝ × ℝ) (hp : p ∈ (box K).rect) :
    F.planeValue box K α i j p = (F.comp K α i j).eval (box K) p := by
  have hz : 0 ≤ p.2 := valid.z_order.1.trans hp.2.1
  simp [CellMatField.planeValue, labelValueAt, hz]

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}

private def strainEntryBound (D : CellLayerData k C nE nM) (K : Fin D.mesh.count)
    (modes : Finset ℤ) (shift : ℤ) (a b : Fin 3) : ℝ :=
  ∑ n ∈ modes, (cellPolyBound (D.model.strain.comp K (n, shift) a b) +
    cellPolyBound (D.model.strain.comp K (n, shift) b a)) / 2

private def gradEntryBound (D : CellLayerData k C nE nM) (K : Fin D.mesh.count)
    (modes : Finset ℤ) (shift : ℤ) (a b : Fin 3) : ℝ :=
  ∑ n ∈ modes, cellPolyBound (D.model.vorticityGrad.comp K (n, shift) a b)

/-- Square of the coefficient Frobenius upper bound on the symmetrized strain
matrix for the actual modes and common shift of the group. -/
def strainWaveSqBound (D : CellLayerData k C nE nM) (K : Fin D.mesh.count)
    {V : Type} (q : PotentialData V) (i : Fin q.groupCount) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3,
    (strainEntryBound D K ((q.groupHarmonics i).image Prod.fst) (q.groupShift i) a b)^2

/-- Square of the coefficient Frobenius upper bound on the vorticity-gradient
matrix for the actual modes and common shift of the group. -/
def gradWaveSqBound (D : CellLayerData k C nE nM) (K : Fin D.mesh.count)
    {V : Type} (q : PotentialData V) (i : Fin q.groupCount) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3,
    (gradEntryBound D K ((q.groupHarmonics i).image Prod.fst) (q.groupShift i) a b)^2

theorem strainWaveSqBound_sound (D : CellLayerData k C nE nM) (K : Fin D.mesh.count)
    (valid : IsCellBox (D.mesh.box K)) {V : Type} (q : PotentialData V) (i : Fin q.groupCount)
    (p : ℝ × ℝ) (hp : p ∈ (D.mesh.box K).rect) (θ : ℝ) (u : Fin 3 → ℂ) :
    cnormSq (waveStrain (waveEntry D K q i) p θ u) ≤ strainWaveSqBound D K q i * cnormSq u := by
  unfold waveStrain strainWaveSqBound
  apply matrix_bound
  intro a b
  simp only [waveEntry, waveEntryOf, strainEntryBound]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, phase_norm, one_mul, norm_div, Complex.norm_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [planeValue_on_rect _ _ _ valid _ _ _ _ hp]
    exact cellPolyBound_sound (D.mesh.box K) valid _ p hp
  · rw [planeValue_on_rect _ _ _ valid _ _ _ _ hp]
    exact cellPolyBound_sound (D.mesh.box K) valid _ p hp

theorem gradWaveSqBound_sound (D : CellLayerData k C nE nM) (K : Fin D.mesh.count)
    (valid : IsCellBox (D.mesh.box K)) {V : Type} (q : PotentialData V) (i : Fin q.groupCount)
    (p : ℝ × ℝ) (hp : p ∈ (D.mesh.box K).rect) (θ : ℝ) (u : Fin 3 → ℂ) :
    cnormSq (waveGrad (waveEntry D K q i) p θ u) ≤ gradWaveSqBound D K q i * cnormSq u := by
  unfold waveGrad gradWaveSqBound
  apply matrix_bound
  intro a b
  simp only [waveEntry, waveEntryOf, gradEntryBound, curlGradLift_eval]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, phase_norm, one_mul, planeValue_on_rect _ _ _ valid _ _ _ _ hp]
  exact cellPolyBound_sound (D.mesh.box K) valid _ p hp

/-- The diagonal sum in physical monomials after converting each decoded
vorticity-gradient diagonal entry from its own reference coefficients. -/
def vorticityTracePoly (D : CellLayerData k C nE nM) (K : Fin D.mesh.count) (ι : ℤ × ℤ) : Poly :=
  ∑ a : Fin 3, reference (D.mesh.box K) (D.model.vorticityGrad.comp K ι a a).coef

theorem vorticityTracePoly_at (D : CellLayerData k C nE nM) (K : Fin D.mesh.count)
    (ι : ℤ × ℤ) (p : ℝ × ℝ) :
    atPoint p (vorticityTracePoly D K ι) =
      ∑ a : Fin 3, (D.model.vorticityGrad.comp K ι a a).eval (D.mesh.box K) p := by
  simp only [vorticityTracePoly, map_sum, reference_at]
  rfl

/-- Both raw labels are checked because the trace condition quantifies over
the entire plane, including the reflected branch below the equator. -/
theorem waveTrace_of_coefficients (D : CellLayerData k C nE nM) (K : Fin D.mesh.count)
    {V : Type} (q : PotentialData V) (i : Fin q.groupCount)
    (trace : ∀ n ∈ (q.groupHarmonics i).image Prod.fst,
      CoefficientChecks (vorticityTracePoly D K (n, q.groupShift i)) 0 ∧
      CoefficientChecks (vorticityTracePoly D K (labelFlip (n, q.groupShift i))) 0)
    (p : ℝ × ℝ) (θ : ℝ) : waveTrace (waveEntry D K q i) p θ = 0 := by
  unfold waveTrace
  simp only [waveEntry, waveEntryOf, curlGradLift_eval]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro n hn
  rw [← Finset.mul_sum]
  have hsign (a : Fin 3) : frameSign a * frameSign a = 1 := by
    unfold frameSign
    split_ifs <;> norm_num
  by_cases hz : 0 ≤ p.2
  · simp only [CellMatField.planeValue, labelValueAt, ite_eq_left hz]
    rw [← vorticityTracePoly_at, coefficientChecks_iff.mp (trace n hn).1, map_zero, mul_zero]
  · simp only [CellMatField.planeValue, labelValueAt, ite_eq_right hz, hsign,
      Complex.ofReal_one, one_mul]
    rw [← vorticityTracePoly_at, coefficientChecks_iff.mp (trace n hn).2, map_zero, mul_zero]

/-- Coefficient budgets and zero diagonal-sum tests for the canonical wave
entry. The group-shift membership test is the same finite label check. -/
structure NativeWaveChecks (P : CouplingEntries D R) : Prop where
  shift : ∀ K i, StrictMargins (fun β : (P.potential K).groupHarmonics i =>
    memberMargin (β.1.2 = (P.potential K).groupShift i))
  majorant : ∀ K i, let q := P.potential K
    WeakMargins (![q.groupStrain i ^ 2 - strainWaveSqBound D K q i,
      q.groupGrad i ^ 2 - gradWaveSqBound D K q i] : Fin 2 → ℝ)
  trace : ∀ K i, let q := P.potential K
    q.groupKappa i = Real.sqrt (7 / 2) → ∀ n ∈ (q.groupHarmonics i).image Prod.fst,
      CoefficientChecks (vorticityTracePoly D K (n, q.groupShift i)) 0 ∧
      CoefficientChecks (vorticityTracePoly D K (labelFlip (n, q.groupShift i))) 0

theorem NativeWaveChecks.sound {P : CouplingEntries D R} (h : NativeWaveChecks P)
    (mesh : IsCellMesh D.mesh) : WaveChecks P where
  shift := h.shift
  majorant K i p hp θ u := by
    apply weakMargins_of_nonneg
    intro a
    let q := P.potential K
    have hu : 0 ≤ cnormSq u := Finset.sum_nonneg fun j _ => sq_nonneg _
    fin_cases a
    · change 0 ≤ q.groupStrain i ^ 2 * cnormSq u - cnormSq (waveStrain (waveEntry D K q i) p θ u)
      exact sub_nonneg.mpr ((strainWaveSqBound_sound D K (mesh.box_valid K) q i p hp θ u).trans
        (mul_le_mul_of_nonneg_right (sub_nonneg.mp ((h.majorant K i).nonneg 0)) hu))
    · change 0 ≤ q.groupGrad i ^ 2 * cnormSq u - cnormSq (waveGrad (waveEntry D K q i) p θ u)
      exact sub_nonneg.mpr ((gradWaveSqBound_sound D K (mesh.box_valid K) q i p hp θ u).trans
        (mul_le_mul_of_nonneg_right (sub_nonneg.mp ((h.majorant K i).nonneg 1)) hu))
  trace K i hk p θ := weakMargins_of_nonneg fun _ => by
    rw [waveTrace_of_coefficients D K (P.potential K) i (h.trace K i hk)]
    simp

end
end AlpogeBuckmaster.Translation.AssemblyPotential
