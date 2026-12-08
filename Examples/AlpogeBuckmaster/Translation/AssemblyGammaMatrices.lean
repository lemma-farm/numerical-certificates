import Translation.AssemblyGammaProjection
import Translation.AssemblyGammaFields

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open Breakdown.CertCell Assembly CellCalculus
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open AssemblyElimination
open Matrix MeasureTheory
open MvPolynomial (X)
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}

private theorem radial_at (p : ℝ × ℝ) : atPoint p (X 0) = (p.1 : ℂ) := by
  simp [atPoint]

def Profiles.gammaOther (P : Profiles D degree) (K : Fin D.mesh.count) (ι : Label) :
    Matrix (Weight k) (Weight k) ℂ :=
  let F (c : Grad) g := P.poly K ι g c
  vectorGram (D.mesh.box K) (X 0) F F

theorem Profiles.gammaOther_value (P : Profiles D degree) (h : P.AEMatches R)
    (K : Fin D.mesh.count) (valid : IsCellBox (D.mesh.box K)) (ι : Label) (hi : ι ∈ P.labels)
    (w : Weight k → ℂ) :
    quadFormValue (P.gammaOther K ι) w =
      ∫ p in (D.mesh.box K).rect, p.1 * ∑ a : Fin 3, ∑ b : Fin 3,
        ‖pairingProfile D R K w ι p a b‖ ^ 2 := by
  unfold Profiles.gammaOther
  rw [vectorNormGram_value _ valid _ _ _ (fun p => p.1) radial_at]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun c : Grad => P.polyLinear_ae h K ι hi w c)] with p hp
  simp_rw [show ∀ c : Grad, atPoint p (polyLinear (fun g => P.poly K ι g c) w) =
    pairingProfile D R K w ι p c.1 c.2 from hp, Fintype.sum_prod_type]

/-- Finite projected coefficients for the resolved product with rHat. Their
normal equations are checked against all physical monomials of the kept degree. -/
abbrev Projections (R : CellCalculusEntry D) :=
  ∀ (K : Fin D.mesh.count) (ι : D.mesh.resolved K),
    Weight k → Grad → Coeff ((R.layouts K).layout ι.1).degCoef

def Profiles.tail (P : Profiles D degree) (pr : Projections R)
    (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (g : Weight k) (c : Grad) : Poly :=
  radialHat (D.mesh.box K) * P.poly K ι.1 g c - physical (pr K ι g c)

def Profiles.NormalEquations (P : Profiles D degree) (pr : Projections R)
    (K : Fin D.mesh.count) (ι : D.mesh.resolved K) : Prop :=
  ∀ g c (j l : Fin (((R.layouts K).layout ι.1).degCoef+1)),
    finitePair (D.mesh.box K) (lineWeight (D.mesh.box K)) (P.tail pr K ι g c) (monomial j.val l.val) = 0

def Profiles.gammaResolved (P : Profiles D degree) (pr : Projections R)
    (K : Fin D.mesh.count) (ι : D.mesh.resolved K) :
    Matrix (Weight k) (Weight k) ℂ :=
  let F (c : Grad) g := P.tail pr K ι g c
  vectorGram (D.mesh.box K) (lineWeight (D.mesh.box K)) F F

theorem Profiles.gammaResolved_value (P : Profiles D degree) (pr : Projections R) (h : P.AEMatches R)
    (K : Fin D.mesh.count) (valid : IsCellBox (D.mesh.box K)) (ι : D.mesh.resolved K) (hi : ι.1 ∈ P.labels)
    (normal : P.NormalEquations pr K ι) (w : Weight k → ℂ) :
    quadFormValue (P.gammaResolved pr K ι) w =
      ∑ a : Fin 3, ∑ b : Fin 3, (D.mesh.box K).tailNormSq ((R.layouts K).layout ι.1).degCoef
        (fun p => (CellScalars.rHat (D.mesh.box K) p : ℂ) * pairingProfile D R K w ι.1 p a b) := by
  let box := D.mesh.box K
  unfold Profiles.gammaResolved vectorGram
  rw [form_sum]
  let target (c : Grad) := box.tailNormSq ((R.layouts K).layout ι.1).degCoef
    (fun p => (CellScalars.rHat box p : ℂ) * pairingProfile D R K w ι.1 p c.1 c.2)
  change _ = ∑ a, ∑ b, target (a,b)
  rw [← Fintype.sum_prod_type target]
  apply Finset.sum_congr rfl
  intro c _
  let F (g : Weight k) := P.poly K ι.1 g c
  let C₀ (g : Weight k) := physical (pr K ι g c)
  let H := polyLinear (fun g => radialHat box * F g) w
  let J := polyLinear C₀ w
  have htail : H - J = polyLinear (fun g => P.tail pr K ι g c) w :=
    polyLinear_sub _ _ w
  have hH : (fun p => (CellScalars.rHat box p : ℂ) * pairingProfile D R K w ι.1 p c.1 c.2)
      =ᵐ[volume.restrict box.rect] fun p => atPoint p H := by
    filter_upwards [radialHat_ae box, P.polyLinear_ae h K ι.1 hi w c] with p hp hP
    rw [← hP, hp]
    simp only [H, polyLinear_at, map_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    dsimp only [F]
    ring
  have hJ : (fun p => atPoint p J) ∈ polyFn ((R.layouts K).layout ι.1).degCoef
      ((R.layouts K).layout ι.1).degCoef := polyLinear_mem _ _
  have orth (j l : Fin (((R.layouts K).layout ι.1).degCoef+1)) :
      finitePair box (lineWeight box) (H - J) (monomial j.val l.val) = 0 := by
    rw [htail, finitePair_linear_left _ valid]
    apply Finset.sum_eq_zero
    intro g _
    rw [normal g c j l, mul_zero]
  rw [finiteGram_value _ valid]
  have e : target c = (finitePair box (lineWeight box) (H - J) (H - J)).re :=
    tailNormSq_eq box valid _ H J hH hJ orth
  simpa only [htail] using e.symm

private def gammaCharge (K : Fin D.mesh.count) (Q : PairingData k) (ι : Label) :
    Matrix (CellVars D R K) (CellVars D R K) ℂ :=
  (((4 * Q.gammaWeight ι)⁻¹ : ℝ) : ℂ) •
    ((weightMap K)ᴴ * Q.gammaGram ι * weightMap K)

def Profiles.keptMatrix (P : Profiles D degree) (K : Fin D.mesh.count) (Q : PairingData k) :
    Matrix (CellVars D R K) (CellVars D R K) ℂ :=
  (∑ ι : D.mesh.resolved K, if ι.1 ∈ P.labels then
    vectorGram (D.mesh.box K) (X 0) (lowGradPoly K ι)
      (fun c => pullback (weightMap K) (fun g => P.poly K ι.1 g c))
    else 0) - ∑ ι ∈ Q.gammaModes, gammaCharge (R := R) K Q ι

theorem Profiles.keptMatrix_value (P : Profiles D degree) (h : P.AEMatches R)
    (K : Fin D.mesh.count) (valid : IsCellBox (D.mesh.box K)) (Q : PairingData k)
    (x : CellVars D R K → ℂ) :
    quadFormValue (P.keptMatrix K Q) x = pairingExact D R K Q x := by
  unfold Profiles.keptMatrix pairingExact
  rw [form_sub, form_sum, form_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro ι _
    rw [← h.labels]
    split_ifs with hi
    · rw [vectorGram_value _ valid _ _ _ _ (fun p => p.1) radial_at]
      simp_rw [lowGradPoly_value K ι, polyLinear_pullback, weightMap_value]
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr (fun c : Grad => P.polyLinear_ae h K ι.1 hi (pairWeightOf x) c)] with p hp
      simp_rw [show ∀ c : Grad, atPoint p (polyLinear (fun g => P.poly K ι.1 g c) (pairWeightOf x)) =
        pairingProfile D R K (pairWeightOf x) ι.1 p c.1 c.2 from hp, Fintype.sum_prod_type]
    · rw [quadFormValue, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re]
  · apply Finset.sum_congr rfl
    intro ι _
    unfold gammaCharge
    rw [form_real_smul, form_restrict, weightMap_value]
    simp [Coupling.quadForm, quadFormValue, div_eq_mul_inv, mul_comm]

end
end AlpogeBuckmaster.Translation.AssemblyGamma
