import Translation.AssemblyPotential
import Translation.AssemblyGammaProjection

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula Assembly CellCalculus
open AssemblyGamma AssemblyElimination MeasureTheory Matrix
open AssemblyRows (WeakMargins)
open private lowProfileForm lowProfileForm_apply sourceBasis sourceBasis_sum from Translation.AssemblyPotentialSource
noncomputable section
variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}

def tailDegree (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (j : Fin 12) : ℕ :=
  let d := ((R.layouts K).layout ι.1).degCoef
  if j.val < 9 then d else d - 1

def tailUnweightedForm (P : CouplingEntries D R) (K : Fin D.mesh.count) (ι : D.mesh.resolved K)
    (j : Fin 12) (p : ℝ × ℝ) : (CellVars D R K → ℂ) →ₗ[ℂ] ℂ :=
  let q := P.potential K
  potentialSourceForm P K ι.1 p j +
    (∑ l : Fin 12, (R.leaves K).localMatrix ι.1 p j l • lowProfileForm K ι p l).comp
      (LinearMap.id - q.bandProjection.mulVecLin)

theorem tailUnweightedForm_apply (P : CouplingEntries D R) (K : Fin D.mesh.count)
    (ι : D.mesh.resolved K) (j : Fin 12) (x : CellVars D R K → ℂ) (p : ℝ × ℝ) :
    tailUnweightedForm P K ι j p x =
      (∑ ι' : D.mesh.resolved K, ∑ j', (P.potential K).couplingModel (ι.1 - ι'.1) p j j' *
        lowProfile D R K ι' (upperPart D R K (P.potential K) x) p j') +
      ∑ j', (R.leaves K).localMatrix ι.1 p j j' * lowProfile D R K ι
        (upperPart D R K (P.potential K) x) p j' := by
  simp only [tailUnweightedForm, LinearMap.add_apply, potentialSourceForm_apply, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    Matrix.mulVecLin_apply, lowProfileForm_apply, smul_eq_mul, upperPart]

def tailField (P : CouplingEntries D R) (K : Fin D.mesh.count) (ι : D.mesh.resolved K)
    (j : Fin 12) (x : CellVars D R K → ℂ) (p : ℝ × ℝ) : ℂ :=
  (CellScalars.rHat (D.mesh.box K) p : ℂ) * tailUnweightedForm P K ι j p x

/-- Physical polynomial coefficients of the tail and its projection, indexed by the
same pair of native mode and variable axes as the original matrix. -/
structure PortPolys (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) where
  field : ∀ (K : Fin D.mesh.count) (_ι : D.mesh.resolved K) (_j : Fin 12), CellVars D R K → Poly
  project : ∀ (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (j : Fin 12),
    CellVars D R K → Coeff (tailDegree (R := R) K ι j)

def PortPolys.weighted (Q : PortPolys D R) (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (j : Fin 12)
    (d : CellVars D R K) : Poly :=
  radialHat (D.mesh.box K) * Q.field K ι j d

def PortPolys.residual (Q : PortPolys D R) (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (j : Fin 12)
    (d : CellVars D R K) : Poly :=
  Q.weighted K ι j d - physical (Q.project K ι j d)

structure PortChecks (P : CouplingEntries D R) (Q : PortPolys D R) : Prop where
  field : ∀ K ι j d, ∀ p ∈ (D.mesh.box K).rect, WeakMargins (fun _ : Fin 1 =>
    -‖tailUnweightedForm P K ι j p (sourceBasis K d) - atPoint p (Q.field K ι j d)‖ ^ 2)
  normal : ∀ K ι j d, WeakMargins
    (fun ab : Fin (tailDegree (R := R) K ι j + 1) × Fin (tailDegree (R := R) K ι j + 1) =>
      -‖finitePair (D.mesh.box K) (lineWeight (D.mesh.box K))
        (Q.residual K ι j d) (monomial ab.1.val ab.2.val)‖ ^ 2)

private theorem tailField_match {P : CouplingEntries D R} {Q : PortPolys D R} (h : PortChecks P Q)
    (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (j : Fin 12) (x : CellVars D R K → ℂ) :
    tailField P K ι j x =ᵐ[volume.restrict (D.mesh.box K).rect]
      fun p => atPoint p (polyLinear (Q.weighted K ι j) x) := by
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc :
    MeasurableSet (D.mesh.box K).rect), radialHat_ae (D.mesh.box K)] with p hp hr
  let f := tailUnweightedForm P K ι j p
  have unit (d : CellVars D R K) : f (sourceBasis K d) = atPoint p (Q.field K ι j d) := by
    have margin := (h.field K ι j d p hp).nonneg 0
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp (le_antisymm (neg_nonneg.mp margin) (sq_nonneg _))))
  have sum : f x = ∑ d, x d * atPoint p (Q.field K ι j d) := by
    simp only [← unit, ← smul_eq_mul, ← map_smul, ← map_sum, sourceBasis_sum]
  change (CellScalars.rHat (D.mesh.box K) p : ℂ) * f x = _
  change (CellScalars.rHat (D.mesh.box K) p : ℂ) = _ at hr
  rw [hr, sum, Finset.mul_sum, polyLinear_at]
  apply Finset.sum_congr rfl
  intro d _
  simp only [PortPolys.weighted, map_mul]
  ring

def portCost (P : CouplingEntries D R) (Q : PortPolys D R) (K : Fin D.mesh.count) :
    Matrix (CellVars D R K) (CellVars D R K) ℂ :=
  ∑ ι : D.mesh.resolved K, ∑ j : Fin 12,
    let q := P.potential K
    let w := if j.val < 9 then q.strainBalance ι.1 else q.velBalance ι.1
    ((w⁻¹ : ℝ) : ℂ) • finiteGram (D.mesh.box K) (lineWeight (D.mesh.box K)) (Q.residual K ι j) (Q.residual K ι j)

def portResidual (P : CouplingEntries D R) (Q : PortPolys D R) (K : Fin D.mesh.count) :
    Matrix (CellVars D R K) (CellVars D R K) ℂ :=
  (P.potential K).portForm - portCost P Q K

private theorem tailNorm_exact {P : CouplingEntries D R} {Q : PortPolys D R}
    (h : PortChecks P Q) (mesh : IsCellMesh D.mesh) (K : Fin D.mesh.count) (ι : D.mesh.resolved K)
    (j : Fin 12) (x : CellVars D R K → ℂ) :
    quadFormValue (finiteGram (D.mesh.box K) (lineWeight (D.mesh.box K)) (Q.residual K ι j)
      (Q.residual K ι j)) x =
      (D.mesh.box K).tailNormSq (tailDegree (R := R) K ι j) (tailField P K ι j x) := by
  rw [finiteGram_value _ (mesh.box_valid K)]
  let F := polyLinear (Q.weighted K ι j) x
  let C := polyLinear (fun d => physical (Q.project K ι j d)) x
  have eq : F - C = polyLinear (Q.residual K ι j) x := polyLinear_sub _ _ _
  rw [← eq]
  refine (tailNormSq_eq _ (mesh.box_valid K) (tailField P K ι j x) F C (tailField_match h K ι j x)
    (polyLinear_mem (Q.project K ι j) x) ?_).symm
  intro a b
  rw [eq, finitePair_linear_left _ (mesh.box_valid K)]
  apply Finset.sum_eq_zero
  intro d _
  have norm := (h.normal K ι j d).nonneg (a, b)
  have zero := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (neg_nonneg.mp norm) (sq_nonneg _)))
  rw [zero, mul_zero]

private theorem tailSum (P : CouplingEntries D R) (K : Fin D.mesh.count) (ι : D.mesh.resolved K)
    (x : CellVars D R K → ℂ) :
    (∑ j : Fin 12,
      (if j.val < 9 then (P.potential K).strainBalance ι.1 else (P.potential K).velBalance ι.1)⁻¹ *
        (D.mesh.box K).tailNormSq (tailDegree (R := R) K ι j) (tailField P K ι j x)) =
      couplingTailFull D R K (P.potential K) x ι true / (P.potential K).strainBalance ι.1 +
        couplingTailFull D R K (P.potential K) x ι false / (P.potential K).velBalance ι.1 := by
  unfold couplingTailFull
  simp only [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have field : tailField P K ι j x = fun p =>
      (CellScalars.rHat (D.mesh.box K) p : ℂ) *
        ((∑ ι' : D.mesh.resolved K, ∑ j', (P.potential K).couplingModel (ι.1 - ι'.1) p j j' *
            lowProfile D R K ι' (upperPart D R K (P.potential K) x) p j') +
          ∑ j', (R.leaves K).localMatrix ι.1 p j j' * lowProfile D R K ι
            (upperPart D R K (P.potential K) x) p j') := by
    funext p
    rw [tailField, tailUnweightedForm_apply]
  by_cases hj : j.val < 9 <;> simp [hj, tailDegree, field, mul_comm]

/-- A residual matrix computed by finite line-weight moments satisfies the
port replay identity after checking the individual projection equations. -/
theorem portResidual_eval {P : CouplingEntries D R} {Q : PortPolys D R} (h : PortChecks P Q)
    (mesh : IsCellMesh D.mesh) (K : Fin D.mesh.count) (x : CellVars D R K → ℂ) :
    quadFormValue (portResidual P Q K) x = portMargin P K x := by
  rw [portResidual, form_sub, portMargin]
  congr 1
  unfold portCost
  rw [form_sum]
  apply Finset.sum_congr rfl
  intro ι _
  rw [form_sum]
  simp_rw [form_real_smul, tailNorm_exact h mesh K]
  exact tailSum P K ι x

end
end AlpogeBuckmaster.Translation.AssemblyPotential
