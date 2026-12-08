import Translation.AssemblyGammaPolynomials
import Certificate.ComplexNode

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open NumericalCertificates RealNode
open Breakdown.CertCell Assembly CellCalculus
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open MeasureTheory
noncomputable section

abbrev Label := ℤ × ℤ
abbrev Weight (k : ℕ) := Fin k ⊕ Fin k
abbrev Grad := Fin 3 × Fin 3

/-- The pair-profile table uses physical coefficients and the paper's two
actuator axes. The same packed profiles are used for sources and all Gram tests. -/
structure Profiles (D : CellLayerData k C nE nM) (degree : ℕ) where
  labels : Finset Label
  coefficients : ∀ _ : Fin D.mesh.count,
    Tensor ⟨.complex, [Fintype.card labels, k+k, 3, 3, degree+1, degree+1]⟩

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}

private def profileCoord (m : Fin modes) (g : Fin width) (a b : Fin 3)
    (i j : Fin (d+1)) : Coord [modes, width, 3, 3, d+1, d+1] :=
  Fin.cases m (Fin.cases g (Fin.cases a (Fin.cases b (Fin.cases i (Fin.cases j (fun r => Fin.elim0 r))))))

def Profiles.poly (P : Profiles D degree) (K : Fin D.mesh.count)
    (ι : Label) (g : Weight k) (c : Grad) : Poly :=
  if h : ι ∈ P.labels then
    physical fun i j => P.coefficients K (profileCoord (Fintype.equivFin P.labels ⟨ι,h⟩)
      (finSumFinEquiv g) c.1 c.2 i j)
  else 0

def Profiles.decode (P : Profiles D degree) (K : Fin D.mesh.count) (g : Weight k)
    (ι : Label) (p : ℝ × ℝ) (a b : Fin 3) : ℂ :=
  atPoint p (P.poly K ι g (a,b))

theorem Profiles.regular (P : Profiles D degree) (K : Fin D.mesh.count) (g : Weight k)
    (ι : Label) (a b : Fin 3) :
    AEStronglyMeasurable (fun p => P.decode K g ι p a b) (volume.restrict (D.mesh.box K).rect) ∧
      ∃ c : ℝ, ∀ p ∈ (D.mesh.box K).rect, ‖P.decode K g ι p a b‖ ≤ c := by
  have h := continuous_atPoint (P.poly K ι g (a,b))
  exact ⟨h.aestronglyMeasurable, (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn h.continuousOn⟩

structure Profiles.Matches (P : Profiles D degree) (R : CellCalculusEntry D) : Prop where
  labels : P.labels = R.pairLabels
  profiles : ∀ K, ∀ ι ∈ P.labels, ∀ g p a b, P.decode K g ι p a b = R.pairProfile K g ι p a b

/-- Moment comparisons ignore changes on the boundary of a cell. -/
structure Profiles.AEMatches (P : Profiles D degree) (R : CellCalculusEntry D) : Prop where
  labels : P.labels = R.pairLabels
  profiles : ∀ K, ∀ ι ∈ P.labels, ∀ g a b,
    (fun p => P.decode K g ι p a b) =ᵐ[volume.restrict (D.mesh.box K).rect]
      fun p => R.pairProfile K g ι p a b

/-- The band source condition retains its full pointwise requirement. -/
def Profiles.ExactBand (P : Profiles D degree) (R : CellCalculusEntry D) : Prop :=
  ∀ K, ∀ ι ∈ D.mesh.band K, ι ∈ P.labels → ∀ g p a b,
    P.decode K g ι p a b = R.pairProfile K g ι p a b

theorem Profiles.Matches.ae {P : Profiles D degree} {R : CellCalculusEntry D}
    (h : P.Matches R) : P.AEMatches R :=
  ⟨h.labels, fun K ι hi g a b => Filter.Eventually.of_forall fun p => h.profiles K ι hi g p a b⟩

theorem Profiles.Matches.exactBand {P : Profiles D degree} {R : CellCalculusEntry D}
    (h : P.Matches R) : P.ExactBand R :=
  fun K ι _ hi => h.profiles K ι hi

def Profiles.withProfiles (P : Profiles D degree) (R : CellCalculusEntry D) : CellCalculusEntry D :=
  { R with pairLabels := P.labels, pairProfile := P.decode }

theorem Profiles.withProfiles_matches (P : Profiles D degree) (R : CellCalculusEntry D) :
    P.Matches (P.withProfiles R) :=
  ⟨rfl, fun _ _ _ _ _ _ _ => rfl⟩

theorem Profiles.polyLinear_matches (P : Profiles D degree) (h : P.Matches R)
    (K : Fin D.mesh.count) (ι : Label) (hi : ι ∈ P.labels)
    (w : Weight k → ℂ) (p : ℝ × ℝ) (c : Grad) :
    atPoint p (polyLinear (fun g => P.poly K ι g c) w) =
      pairingProfile D R K w ι p c.1 c.2 := by
  simp only [polyLinear_at, pairingProfile]
  apply Finset.sum_congr rfl
  intro g _
  rw [show atPoint p (P.poly K ι g c) = R.pairProfile K g ι p c.1 c.2 from
    h.profiles K ι hi g p c.1 c.2]

theorem Profiles.polyLinear_ae (P : Profiles D degree) (h : P.AEMatches R)
    (K : Fin D.mesh.count) (ι : Label) (hi : ι ∈ P.labels) (w : Weight k → ℂ) (c : Grad) :
    (fun p => atPoint p (polyLinear (fun g => P.poly K ι g c) w)) =ᵐ[volume.restrict (D.mesh.box K).rect]
      fun p => pairingProfile D R K w ι p c.1 c.2 := by
  filter_upwards [ae_all_iff.mpr (fun g => h.profiles K ι hi g c.1 c.2)] with p hp
  simp only [polyLinear_at, pairingProfile]
  apply Finset.sum_congr rfl
  intro g _
  exact congrArg (w g * ·) (hp g)

theorem Profiles.polyLinear_onBand (P : Profiles D degree) (h : P.ExactBand R)
    (K : Fin D.mesh.count) (ι : Label) (hb : ι ∈ D.mesh.band K) (hi : ι ∈ P.labels)
    (w : Weight k → ℂ) (p : ℝ × ℝ) (c : Grad) :
    atPoint p (polyLinear (fun g => P.poly K ι g c) w) =
      pairingProfile D R K w ι p c.1 c.2 := by
  simp only [polyLinear_at, pairingProfile]
  apply Finset.sum_congr rfl
  intro g _
  exact congrArg (w g * ·) (h K ι hb hi g p c.1 c.2)

end
end AlpogeBuckmaster.Translation.AssemblyGamma
