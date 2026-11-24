import Translation.AssemblyPotentialNativeProfile
import Translation.AssemblyPotentialNativeProfileMatrices
import Translation.AssemblyPotentialNativeCharges
import Translation.AssemblyCellBlocks

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open Breakdown Breakdown.CertCell Assembly CellCalculus CellCalculusRecord
open AssemblyGamma AssemblyCellBlocks NumericalCertificates
open AssemblyRows (WeakMargins)
open private sourceBasis from Translation.AssemblyPotentialSource
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}

/-- A comparison over the finite union of the coefficient supports. Both
polynomials have coefficient zero everywhere outside that union. -/
def CoefficientChecks (F G : Poly) : Prop :=
  WeakMargins (fun a : ↥(F.support ∪ G.support : Finset (Fin 2 →₀ ℕ)) =>
    -‖F.coeff a.val - G.coeff a.val‖ ^ 2)

theorem coefficientChecks_iff {F G : Poly} : CoefficientChecks F G ↔ F = G := by
  classical
  constructor
  · intro h
    ext a
    by_cases ha : a ∈ F.support ∪ G.support
    · have hh := WeakMargins.nonneg h ⟨a, ha⟩
      change 0 ≤ -‖F.coeff a - G.coeff a‖ ^ 2 at hh
      exact sub_eq_zero.mp (norm_eq_zero.mp
        (sq_eq_zero_iff.mp (le_antisymm (neg_nonneg.mp hh) (sq_nonneg _))))
    · rw [MvPolynomial.notMem_support_iff.mp (fun h => ha (Finset.mem_union_left _ h)),
        MvPolynomial.notMem_support_iff.mp (fun h => ha (Finset.mem_union_right _ h))]
  · rintro rfl
    unfold CoefficientChecks
    exact weakMargins_of_nonneg fun a => by simp

private theorem upperProfilePoly_at_basis (P : CouplingEntries D R) (K : Fin D.mesh.count)
    (ι : D.mesh.resolved K) (j : Fin 12) (d : CellVars D R K) (p : ℝ × ℝ) :
    atPoint p (upperProfilePoly P K ι j d) =
      lowProfile D R K ι (upperPart D R K (P.potential K) (sourceBasis K d)) p j := by
  classical
  rw [← upperProfilePoly_value P K ι j (sourceBasis K d) p]
  simp [polyLinear, sourceBasis, Pi.single_apply, ite_mul, Finset.sum_ite_eq']

/-- The unweighted coupling source on a native variable column. -/
def sourceColumnPoly (P : CouplingEntries D R) (K : Fin D.mesh.count)
    (ι : ℤ × ℤ) (j : Fin 12) (d : CellVars D R K) : Poly :=
  ∑ ℓ : D.mesh.resolved K, ∑ a : Fin 12, couplingPoly D K (ι - ℓ.val) j a *
    upperProfilePoly P K ℓ a d

theorem sourceColumnPoly_at {P : CouplingEntries D R} (h : Canonical P)
    (K : Fin D.mesh.count) (ι : ℤ × ℤ) (j : Fin 12) (d : CellVars D R K) (p : ℝ × ℝ) :
    atPoint p (sourceColumnPoly P K ι j d) = potentialSourceForm P K ι p j (sourceBasis K d) := by
  rw [potentialSourceForm_apply]
  simp only [sourceColumnPoly, map_sum, map_mul, couplingPoly_at, ← h.coupling, upperProfilePoly_at_basis]

section NativePort

variable {shift : RowShift.Layout n} (l : FiniteLayout T shift k) (w : Tensor T)
  (D₀ : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D₀.mesh)
local notation "D'" => l.withCharges w D₀ same
local notation "R'" => l.decodeWithPins w D₀ same

/-- The port field adds the local matrix action to the model coupling source.
The radius weight belongs to the separate projection check. -/
def nativePortColumnPoly (P : CouplingEntries D' R') (K : Fin D₀.mesh.count)
    (ι : D₀.mesh.resolved K) (j : Fin 12) (d : CellVars D' R' K) : Poly :=
  sourceColumnPoly P K ι.val j d +
    ∑ a : Fin 12, nativeLocalMatrixPoly l w D₀ same K ι.val j a * upperProfilePoly P K ι a d

theorem nativePortColumnPoly_at {P : CouplingEntries D' R'} (h : Canonical P) (K : Fin D₀.mesh.count)
    (ι : D₀.mesh.resolved K) (j : Fin 12) (d : CellVars D' R' K) (p : ℝ × ℝ) :
    atPoint p (nativePortColumnPoly l w D₀ same P K ι j d) =
      tailUnweightedForm P K ι j p (sourceBasis (D := D') (R := R') K d) := by
  let x := sourceBasis (D := D') (R := R') K d
  rw [nativePortColumnPoly, map_add, tailUnweightedForm_apply (D := D') (R := R') P K ι j x p,
    sourceColumnPoly_at (D := D') (R := R') h K ι.val j d p,
    potentialSourceForm_apply (D := D') (R := R') P K ι.val p j x]
  congr 1
  simp only [map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [nativeLocalMatrixPoly_at l w D₀ same K ι.val p j i,
    upperProfilePoly_at_basis (D := D') (R := R') P K ι i d p]

/-- Recover the field premise of the port replay using coefficient comparisons
against the actual model and leaf polynomials. -/
theorem nativePortField_of_coefficients {P : CouplingEntries D' R'} {Q : PortPolys D' R'}
    (h : Canonical P) (tests : ∀ K ι j d,
      CoefficientChecks (nativePortColumnPoly l w D₀ same P K ι j d) (Q.field K ι j d)) :
    ∀ K ι j d, ∀ p ∈ (D₀.mesh.box K).rect, WeakMargins (fun _ : Fin 1 =>
      -‖tailUnweightedForm P K ι j p (sourceBasis (D := D') (R := R') K d) -
        atPoint p (Q.field K ι j d)‖ ^ 2) := by
  intro K ι j d p _
  have eq := coefficientChecks_iff.mp (tests K ι j d)
  rw [← nativePortColumnPoly_at l w D₀ same h K ι j d p, eq]
  exact weakMargins_of_nonneg fun i => by simp

end NativePort

/-- The stored source table uses the reference coordinate convention of the
assembly block decoder. -/
def storedSourcePoly (L : Axes D R) (w : Tables L) (K : Fin D.mesh.count)
    (ι : ℤ × ℤ) (j : Fin 12) (d : CellVars D R K) : Poly :=
  reference (D.mesh.box K) ((bandFields L w K).potential ι d j)

theorem storedSourcePoly_at (L : Axes D R) (w : Tables L)
    (actuatorModel : Fin D.mesh.count → ℕ → ℝ → Space → Space) (K : Fin D.mesh.count)
    (ι : D.mesh.band K) (j : Fin 12) (d : CellVars D R K) (p : ℝ × ℝ) :
    atPoint p (storedSourcePoly L w K ι.val j d) =
      ((decodeAssembly L w actuatorModel).blocks K).potentialSource ι.val d p j := by
  rw [storedSourcePoly, reference_at]
  exact ((bandFields_matches L w actuatorModel K (D.mesh.band K)).potential
    ι.val ι.property d j p).symm

/-- Compare the stored and computed source columns in physical monomials.
The decoder identity applies throughout the plane. -/
theorem sourceChecks_of_coefficients (L : Axes D R) (w : Tables L)
    (actuatorModel : Fin D.mesh.count → ℕ → ℝ → Space → Space) {P : CouplingEntries D R}
    (h : Canonical P) (tests : ∀ K (ι : D.mesh.band K) d j,
      CoefficientChecks (storedSourcePoly L w K ι.val j d) (sourceColumnPoly P K ι.val j d)) :
    SourceChecks (decodeAssembly L w actuatorModel) P := by
  constructor
  intro K ι d p j
  have eq := coefficientChecks_iff.mp (tests K ι d j)
  rw [← storedSourcePoly_at L w actuatorModel K ι j d p, eq, sourceColumnPoly_at h]
  exact weakMargins_of_nonneg fun i => by simp

end
end AlpogeBuckmaster.Translation.AssemblyPotential
