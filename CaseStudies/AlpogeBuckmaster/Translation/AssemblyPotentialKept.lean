import Translation.AssemblyPotential
import Translation.AssemblyGammaPolynomials

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula Assembly CellCalculus
open AssemblyGamma AssemblyElimination MeasureTheory Matrix
open AssemblyRows (WeakMargins)
open private moment_sum moment_scale from Translation.AssemblyGammaPolynomials

noncomputable section
variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}
variable {P : CouplingEntries D R}

private def atMatrix {V : Type} (M : Matrix V V Poly) (p : ℝ × ℝ) : Matrix V V ℂ :=
  fun i j => atPoint p (M i j)

private def momentMatrix {V : Type} (box : CellBox) (M : Matrix V V Poly) : Matrix V V ℂ :=
  fun i j => moment box (M i j)

private theorem momentMatrix_eval {V : Type} [Fintype V] (box : CellBox) (valid : IsCellBox box)
    (M : Matrix V V Poly) (x : V → ℂ) :
    quadFormValue (momentMatrix box M) x = ∫ p in box.rect, quadFormValue (atMatrix M p) x := by
  let F : Poly := ∑ i, ∑ j, MvPolynomial.C (star (x i) * x j) * M i j
  have combine (g : Matrix V V ℂ) :
      (star x ⬝ᵥ g *ᵥ x) = ∑ i, ∑ j, (star (x i) * x j) * g i j := by
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hF : quadFormValue (momentMatrix box M) x = (moment box F).re := by
    unfold quadFormValue F
    rw [combine]
    simp only [moment_sum box valid, moment_scale box valid, momentMatrix]
  rw [hF, moment_eq box valid]
  have integrable : IntegrableOn (fun p => atPoint p F) box.rect volume :=
    (continuous_atPoint F).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc : IsCompact box.rect)
  calc
    _ = ∫ p in box.rect, (atPoint p F).re := (integral_re integrable).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with p
      unfold quadFormValue
      rw [combine]
      simp [F, atMatrix, atPoint]

/-- The elementary integrands retain their paper indices, including those
whose modes overlap or whose charge vanishes. -/
inductive KeptTerm (P : CouplingEntries D R) (K : Fin D.mesh.count)
  | upper (ι ι' : D.mesh.resolved K)
  | mixed (ι ι' : D.mesh.resolved K)
  | localPart (ι : D.mesh.resolved K)
  | absorb (ι : D.mesh.resolved K)
  | group (i : Fin (P.potential K).groupCount) (ι : D.mesh.resolved K)
  | error (ι : D.mesh.resolved K)
  | long (ι : D.mesh.resolved K)
  | high (ι : D.mesh.resolved K)

def density (K : Fin D.mesh.count) (term : KeptTerm P K) (x : CellVars D R K → ℂ) (p : ℝ × ℝ) : ℝ :=
  let q := P.potential K
  let upper := upperPart D R K q x
  let band := bandPart D R K q x
  match term with
  | .upper ι ι' =>
      p.1 * (sesq12 (q.couplingModel (ι.1 - ι'.1) p)
        (lowProfile D R K ι upper p) (lowProfile D R K ι' upper p)).re
  | .mixed ι ι' =>
      p.1 * (sesq12 (q.couplingModel (ι.1 - ι'.1) p)
        (lowProfile D R K ι upper p) (lowProfile D R K ι' band p)).re
  | .localPart ι =>
      p.1 * sesqValue ((R.leaves K).localMatrix ι.1 p) (lowProfile D R K ι band p)
  | .absorb ι => (D.mesh.box K).lineWeight p.1 * absorbValue D R K ι band p
  | .group i ι =>
      p.1 * groupCharge q i (lowVel D R K ι upper p) (pairArray (lowGrad D R K ι upper p))
  | .error ι =>
      p.1 * epsOwnCharge q (lowVel D R K ι upper p) (pairArray (lowGrad D R K ι upper p))
  | .long ι =>
      p.1 * longOwnCharge q ι.1 (lowVel D R K ι upper p) (pairArray (lowGrad D R K ι upper p))
  | .high ι => p.1 * highOwnCharge q (lowProfile D R K ι upper p)

abbrev KeptPolys (P : CouplingEntries D R) :=
  ∀ K, KeptTerm P K → Matrix (CellVars D R K) (CellVars D R K) Poly

/-- At each cell coordinate the indicated elementary density must agree with
the polynomial matrix tested against the same native variable vector. -/
def KeptChecks (P : CouplingEntries D R)
    (S : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop) (Q : KeptPolys P) : Prop :=
  ∀ K (term : KeptTerm P K) x, S K x → ∀ p ∈ (D.mesh.box K).rect,
    WeakMargins (fun _ : Fin 1 => -(density K term x p - quadFormValue (atMatrix (Q K term) p) x) ^ 2)

private theorem piece_eval {S : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop}
    {Q : KeptPolys P} (h : KeptChecks P S Q) (mesh : IsCellMesh D.mesh)
    (K : Fin D.mesh.count) (term : KeptTerm P K) (x : CellVars D R K → ℂ) (hx : S K x) :
    quadFormValue (momentMatrix (D.mesh.box K) (Q K term)) x = ∫ p in (D.mesh.box K).rect, density K term x p := by
  rw [momentMatrix_eval _ (mesh.box_valid K)]
  apply setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
  intro p hp
  have nonneg := (h K term x hx p hp).nonneg 0
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (neg_nonneg.mp nonneg) (sq_nonneg _)))).symm

def keptResidual (A : AssemblyEntry D R) (P : CouplingEntries D R) (Q : KeptPolys P)
    (K : Fin D.mesh.count) : Matrix (CellVars D R K) (CellVars D R K) ℂ :=
  let q := P.potential K
  let moment := fun t => momentMatrix (D.mesh.box K) (Q K t)
  (∑ ι, ∑ ι', moment (.upper ι ι')) + (2 : ℂ) • (∑ ι, ∑ ι', moment (.mixed ι ι')) -
    (∑ ι, moment (.localPart ι)) - (∑ ι, moment (.absorb ι)) - q.portForm -
    (∑ i, (q.groupBalance i : ℂ) • ∑ ι : D.mesh.resolved K,
      if ι.1 ∈ q.groupModes i then moment (.group i ι) else 0) -
    (∑ ι, moment (.error ι)) - (∑ ι, moment (.long ι)) - (∑ ι, moment (.high ι)) -
    (A.blocks K).potentialKept

private theorem high_eval (K : Fin D.mesh.count) (x : CellVars D R K → ℂ) :
    (∑ ι : D.mesh.resolved K, ∫ p in (D.mesh.box K).rect, density K (.high (P := P) ι) x p) =
      highOwnAmount D K (P.potential K) (D.mesh.resolved K) (upperProfiles D R K (P.potential K) x) := by
  unfold highOwnAmount
  rw [← (D.mesh.resolved K).sum_coe_sort]
  apply Finset.sum_congr rfl
  intro ι _
  simp only [density, upperProfiles, lowAt, dite_eq_left ι.2]

/-- Exact replay of the kept margin from the polynomial kernels and point tests. -/
theorem keptResidual_eval {A : AssemblyEntry D R}
    {S : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop}
    {Q : KeptPolys P} (h : KeptChecks P S Q) (mesh : IsCellMesh D.mesh)
    (K : Fin D.mesh.count) (x : CellVars D R K → ℂ) (hx : S K x) :
    quadFormValue (keptResidual A P Q K) x = keptMargin A P K x := by
  have piece (term : KeptTerm P K) := piece_eval h mesh K term x hx
  have group (i : Fin (P.potential K).groupCount) (ι : D.mesh.resolved K) :
      quadFormValue (if ι.1 ∈ (P.potential K).groupModes i
        then momentMatrix (D.mesh.box K) (Q K (.group i ι)) else 0) x =
      if ι.1 ∈ (P.potential K).groupModes i then
        ∫ p in (D.mesh.box K).rect, density K (.group (P := P) i ι) x p else 0 := by
    by_cases hi : ι.1 ∈ (P.potential K).groupModes i
    · rw [ite_eq_left hi, ite_eq_left hi]
      exact piece (.group i ι)
    · rw [ite_eq_right hi, ite_eq_right hi]
      unfold quadFormValue
      rw [zero_mulVec, dotProduct_zero, Complex.zero_re]
  unfold keptResidual keptMargin potentialExact couplingPair
  rw [← high_eval K x]
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
  simp only [form_sub, form_add, form_sum, form_real_smul, group, piece]
  rfl

end
end AlpogeBuckmaster.Translation.AssemblyPotential
