import Translation.AssemblyPotentialModel
import Translation.AssemblyEliminationFields

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open Breakdown.CertCell Assembly CellCalculus Matrix Breakdown.CellCert.CellFormula
open Breakdown.CellCert.CellAnalysis (pairVec)
open Breakdown.CellCert.CellEnergy (basisFn)
open AssemblyRows (WeakMargins)
noncomputable section
variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}

private abbrev VarForm (K : Fin D.mesh.count) := (CellVars D R K → ℂ) →ₗ[ℂ] ℂ

private def lowGradForm (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (p : ℝ × ℝ) (a b : Fin 3) :
    VarForm (R := R) K :=
  let l := (R.layouts K).layout ι.1
  ∑ n : l.modes, ∑ j : Fin (l.degCoef + 1), ∑ m : Fin (l.degCoef + 1),
    (basisFn l.bases j m p : ℂ) •
      (LinearMap.proj (Sum.inl (Sum.inl ⟨ι, CellDatum.lowStrain n a b j m⟩) : CellVars D R K) : VarForm (R := R) K)

private def lowVelForm (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (p : ℝ × ℝ) (a : Fin 3) :
    VarForm (R := R) K :=
  let l := (R.layouts K).layout ι.1
  ∑ n : l.modes, ∑ j : Fin l.degCoef, ∑ m : Fin l.degCoef,
    (basisFn l.bases j m p : ℂ) •
      (LinearMap.proj (Sum.inl (Sum.inl ⟨ι, CellDatum.lowVelocity n a j m⟩) : CellVars D R K) : VarForm (R := R) K)

private def lowProfileForm (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (p : ℝ × ℝ)
    (j : Fin 12) : VarForm (R := R) K :=
  if h : j.val < 9 then lowGradForm K ι p ⟨j.val / 3, by omega⟩ ⟨j.val % 3, Nat.mod_lt _ (by norm_num)⟩
  else lowVelForm K ι p ⟨j.val - 9, by omega⟩

private theorem lowProfileForm_apply (K : Fin D.mesh.count) (ι : D.mesh.resolved K)
    (x : CellVars D R K → ℂ) (p : ℝ × ℝ) (j : Fin 12) :
    lowProfileForm K ι p j x = lowProfile D R K ι x p j := by
  by_cases h : j.val < 9
  · simp [lowProfileForm, lowProfile, pairVec, h, lowGradForm, lowGrad, lowStrainOf, restrictData, mul_comm]
  · simp [lowProfileForm, lowProfile, pairVec, h, lowVelForm, lowVel, lowVelocityOf, restrictData, mul_comm]

def potentialSourceForm (P : CouplingEntries D R) (K : Fin D.mesh.count) (ι : ℤ × ℤ)
    (p : ℝ × ℝ) (j : Fin 12) : VarForm (R := R) K :=
  let q := P.potential K
  let low := ∑ ℓ : D.mesh.resolved K, ∑ l : Fin 12,
    q.couplingModel (ι - ℓ.1) p j l • lowProfileForm K ℓ p l
  low.comp (LinearMap.id - q.bandProjection.mulVecLin)

theorem potentialSourceForm_apply (P : CouplingEntries D R) (K : Fin D.mesh.count) (ι : ℤ × ℤ)
    (p : ℝ × ℝ) (j : Fin 12) (x : CellVars D R K → ℂ) :
    potentialSourceForm P K ι p j x =
      ∑ ℓ : D.mesh.resolved K, ∑ l, (P.potential K).couplingModel (ι - ℓ.1) p j l *
        lowProfile D R K ℓ (upperPart D R K (P.potential K) x) p l := by
  simp only [potentialSourceForm, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    Matrix.mulVecLin_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, lowProfileForm_apply, upperPart]

open Classical in
private def sourceBasis (K : Fin D.mesh.count) (d : CellVars D R K) : CellVars D R K → ℂ :=
  Pi.single d 1

private theorem sourceBasis_sum (K : Fin D.mesh.count) (x : CellVars D R K → ℂ) :
    (∑ d, x d • sourceBasis K d) = x := by
  classical
  funext d
  simp [sourceBasis, Pi.single_apply, mul_ite]

/-- Check the stored coefficients on the native variable basis of the cell.
The tested expression uses the actual band projection and coupling model. -/
structure SourceChecks (A : AssemblyEntry D R) (P : CouplingEntries D R) : Prop where
  unit : ∀ K (ι : D.mesh.band K) d p j, WeakMargins (fun _ : Fin 1 =>
    -‖(A.blocks K).potentialSource ι.1 d p j - potentialSourceForm P K ι.1 p j (sourceBasis K d)‖ ^ 2)

theorem SourceChecks.sound {A : AssemblyEntry D R} {P : CouplingEntries D R}
    (h : SourceChecks A P) (K : Fin D.mesh.count) (ι : D.mesh.band K)
    (x : CellVars D R K → ℂ) (p : ℝ × ℝ) (j : Fin 12) :
    linearField ((A.blocks K).potentialSource ι.1) x p j =
      ∑ ℓ : D.mesh.resolved K, ∑ l, (P.potential K).couplingModel (ι.1 - ℓ.1) p j l *
        lowProfile D R K ℓ (upperPart D R K (P.potential K) x) p l := by
  rw [← potentialSourceForm_apply]
  let f := potentialSourceForm P K ι.1 p j
  have unit (d : CellVars D R K) : (A.blocks K).potentialSource ι.1 d p j = f (sourceBasis K d) := by
    have test := (h.unit K ι d p j).nonneg 0
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp (le_antisymm (neg_nonneg.mp test) (sq_nonneg _))))
  change (∑ d, x d * (A.blocks K).potentialSource ι.1 d p j) = f x
  simp only [unit, ← smul_eq_mul, ← map_smul, ← map_sum, sourceBasis_sum]

theorem source_bounded_of_fields {A : AssemblyEntry D R} {degree : Fin D.mesh.count → ℕ}
    (fields : ∀ K, AssemblyElimination.BandFields (CellVars D R K) (A.blocks K).rowCount (degree K))
    (fieldMatch : ∀ K, (fields K).Matches (B := A.blocks K) (D.mesh.box K) (D.mesh.band K))
    (K : Fin D.mesh.count) (ι : ℤ × ℤ) (hι : ι ∈ D.mesh.band K) (d : CellVars D R K) (j : Fin 12) :
    IsBoundedOnCell D K (fun p => (A.blocks K).potentialSource ι d p j) :=
  ((fields K).bounded K (fieldMatch K) ι hι j).1 d

end
end AlpogeBuckmaster.Translation.AssemblyPotential
