module
public import Mathlib
/-! Definitions used by the numerical hypotheses of Alpöge–Buckmaster.
Sections follow the upstream statement modules at ad53419de079eb8f95f60313473374624a348546. -/
@[expose] public section
set_option linter.unusedVariables false

/- Breakdown.Defs -/
section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown

abbrev Space := EuclideanSpace ℝ (Fin 3)

def unitVector (i : Fin 3) : Space := EuclideanSpace.single i 1

def divergenceAt (v : Space → Space) (x : Space) : ℝ :=
  ∑ i : Fin 3, (fderiv ℝ v x (unitVector i)) i

def sumSecondPartialsAt (v : Space → Space) (x : Space) : Space :=
  ∑ i : Fin 3, iteratedFDeriv ℝ 2 v x ![unitVector i, unitVector i]

def gradientAt (p : Space → ℝ) (x : Space) : Space :=
  ∑ i : Fin 3, fderiv ℝ p x (unitVector i) • unitVector i

def advectionAt (v : Space → Space) (x : Space) : Space :=
  fderiv ℝ v x (v x)

structure IsSmoothSolution (ν : ℝ) (u₀ : Space → Space)
    (u : ℝ → Space → Space) (p : ℝ → Space → ℝ) : Prop where
  smooth_velocity : ContDiffOn ℝ ∞ (fun z : ℝ × Space => u z.1 z.2) (Set.Ici 0 ×ˢ Set.univ)
  smooth_pressure : ContDiffOn ℝ ∞ (fun z : ℝ × Space => p z.1 z.2) (Set.Ici 0 ×ˢ Set.univ)
  initial : ∀ x, u 0 x = u₀ x
  momentum : ∀ t > 0, ∀ x,
    deriv (fun τ => u τ x) t + advectionAt (u t) x = ν • sumSecondPartialsAt (u t) x - gradientAt (p t) x
  incompressible : ∀ t > 0, ∀ x, divergenceAt (u t) x = 0

def BreakdownOnSpace : Prop :=
  ∀ ν > 0, ∃ u₀ : Space → Space, ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
    (∀ x, divergenceAt u₀ x = 0) ∧
    ¬ ∃ (u : ℝ → Space → Space) (p : ℝ → Space → ℝ), IsSmoothSolution ν u₀ u p ∧
      ∃ C : ℝ, ∀ t ≥ 0, ∫⁻ x, ENNReal.ofReal (‖u t x‖ ^ 2) ≤ ENNReal.ofReal C

def BreakdownOnTorus : Prop :=
  ∀ ν > 0, ∃ u₀ : Space → Space, ContDiff ℝ ∞ u₀ ∧
    (∀ i x, u₀ (x + unitVector i) = u₀ x) ∧ (∀ x, divergenceAt u₀ x = 0) ∧
    ¬ ∃ (u : ℝ → Space → Space) (p : ℝ → Space → ℝ), IsSmoothSolution ν u₀ u p ∧
      ∀ t ≥ 0, ∀ i x, u t (x + unitVector i) = u t x

def SimilarityResidual (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (s : ℝ) (y : Space) : Space :=
  deriv (fun σ => W σ y) s + (1 / 2 : ℝ) • W s y + (1 / 2 : ℝ) • fderiv ℝ (W s) y y
    - sumSecondPartialsAt (W s) y + advectionAt (W s) y + gradientAt (q s) y

def PeriodicSimilarityProfileExists : Prop :=
  ∃ (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (P : ℝ) (R : Space ≃ₗᵢ[ℝ] Space) (C : ℝ),
    0 < P ∧
    ContDiff ℝ ∞ (fun z : ℝ × Space => W z.1 z.2) ∧
    ContDiff ℝ ∞ (fun z : ℝ × Space => q z.1 z.2) ∧
    (∀ s y, SimilarityResidual W q s y = 0) ∧
    (∀ s y, divergenceAt (W s) y = 0) ∧
    (∀ s y, W (s + P) y = R (W s (R.symm y))) ∧
    (∃ s y, W s y ≠ 0) ∧
    (∀ s y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W s) y‖ ≤ C / (1 + ‖y‖) ^ (j + 1)) ∧
    (∀ s y, ‖fderiv ℝ (q s) y‖ ≤ C / (1 + ‖y‖) ^ 3)

def IsTestFunction (φ : Space → ℝ) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

def IsWeakGradient (f : Space → Space) (g : Space → (Space →L[ℝ] Space)) : Prop :=
  LocallyIntegrable f ∧ LocallyIntegrable g ∧
    ∀ φ, IsTestFunction φ → ∀ i : Fin 3,
      ∫ y, φ y • g y (unitVector i) = -∫ y, fderiv ℝ φ y (unitVector i) • f y

def IsSpaceTimeTestField (φ : ℝ → Space → Space) : Prop :=
  ContDiff ℝ ∞ (fun z : ℝ × Space => φ z.1 z.2) ∧
    HasCompactSupport (fun z : ℝ × Space => φ z.1 z.2) ∧ ∀ s y, divergenceAt (φ s) y = 0

def weakSimilarityIntegrand (W : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (φ : ℝ → Space → Space) (z : ℝ × Space) : ℝ :=
  -inner ℝ (W z.1 z.2) (deriv (fun σ => φ σ z.2) z.1)
    - inner ℝ (W z.1 z.2) (φ z.1 z.2)
    - (1 / 2 : ℝ) * inner ℝ (W z.1 z.2) (fderiv ℝ (φ z.1) z.2 z.2)
    + ∑ i : Fin 3, inner ℝ (G z.1 z.2 (unitVector i)) (fderiv ℝ (φ z.1) z.2 (unitVector i))
    - ∑ i : Fin 3, (W z.1 z.2) i * inner ℝ (W z.1 z.2) (fderiv ℝ (φ z.1) z.2 (unitVector i))

def WeakPeriodicSimilarityProfileExists : Prop :=
  ∃ (W : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (P : ℝ) (R : Space ≃ₗᵢ[ℝ] Space) (C : ℝ),
    0 < P ∧
    AEStronglyMeasurable (fun z : ℝ × Space => W z.1 z.2) volume ∧
    AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume ∧
    AEStronglyMeasurable (fun z : ℝ × Space => H z.1 z.2) volume ∧
    (∀ s y, W (s + P) y = R (W s (R.symm y))) ∧
    (∀ s, IsWeakGradient (W s) (G s)) ∧
    (∀ᵐ s, ∀ j : Fin 3, IsWeakGradient (fun y => G s y (unitVector j))
      (fun y => (H s y).flip (unitVector j))) ∧
    (∀ s, ∀ᵐ y, ∑ i : Fin 3, (G s y (unitVector i)) i = 0) ∧
    (∀ s, ∫⁻ y, ENNReal.ofReal (‖W s y‖ ^ 6) ≤ ENNReal.ofReal C) ∧
    (∀ s, ∫⁻ y, ENNReal.ofReal (‖G s y‖ ^ 2) ≤ ENNReal.ofReal C) ∧
    (∫⁻ s in Set.Icc 0 P, ∫⁻ y, ENNReal.ofReal (‖H s y‖ ^ 2)) < ⊤ ∧
    (∀ φ, IsSpaceTimeTestField φ →
      Integrable (weakSimilarityIntegrand W G φ) ∧ ∫ z, weakSimilarityIntegrand W G φ z = 0) ∧
    ¬ (∀ᵐ z : ℝ × Space, W z.1 z.2 = 0)

end Breakdown
end
end

/- Breakdown.Frac.Defs -/
section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown

def secondOrderRemainder (f : Space → Space) (x z : Space) : Space :=
  f (x + z) - f x - fderiv ℝ f x z - (1 / 2 : ℝ) • iteratedFDeriv ℝ 2 f x ![z, z]

def fractionalNormalizer (α : ℝ) : ℝ :=
  ∫ z : Space, ‖z‖ ^ (-(3 + 2 * α)) * (Real.cos (z 0) - 1 + (z 0) ^ 2 / 2)

def fractionalPowerAt (α : ℝ) (f : Space → Space) (x : Space) : Space :=
  (fractionalNormalizer α)⁻¹ • ∫ z : Space, ‖z‖ ^ (-(3 + 2 * α)) • secondOrderRemainder f x z

structure IsFractionalSolution (α ν : ℝ) (u₀ : Space → Space)
    (u : ℝ → Space → Space) (p : ℝ → Space → ℝ) : Prop where
  smooth_velocity : ContDiffOn ℝ ∞ (fun z : ℝ × Space => u z.1 z.2) (Set.Ici 0 ×ˢ Set.univ)
  smooth_pressure : ContDiffOn ℝ ∞ (fun z : ℝ × Space => p z.1 z.2) (Set.Ici 0 ×ˢ Set.univ)
  initial : ∀ x, u 0 x = u₀ x
  momentum : ∀ t > 0, ∀ x,
    deriv (fun τ => u τ x) t + advectionAt (u t) x + ν • fractionalPowerAt α (u t) x =
      -gradientAt (p t) x
  incompressible : ∀ t > 0, ∀ x, divergenceAt (u t) x = 0

def FractionalBreakdownOnSpace (α : ℝ) : Prop :=
  ∀ ν > 0, ∃ u₀ : Space → Space, ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
    (∀ x, divergenceAt u₀ x = 0) ∧
    ¬ ∃ (u : ℝ → Space → Space) (p : ℝ → Space → ℝ), IsFractionalSolution α ν u₀ u p ∧
      ∃ C : ℝ, ∀ t ≥ 0, ∫⁻ x, ENNReal.ofReal (‖u t x‖ ^ 2) ≤ ENNReal.ofReal C

def FractionalBreakdownOnTorus (α : ℝ) : Prop :=
  ∀ ν > 0, ∃ u₀ : Space → Space, ContDiff ℝ ∞ u₀ ∧
    (∀ i x, u₀ (x + unitVector i) = u₀ x) ∧ (∀ x, divergenceAt u₀ x = 0) ∧
    ¬ ∃ (u : ℝ → Space → Space) (p : ℝ → Space → ℝ), IsFractionalSolution α ν u₀ u p ∧
      ∀ t ≥ 0, ∀ i x, u t (x + unitVector i) = u t x

def axialTurn (y : Space) : Space :=
  EuclideanSpace.single 0 (-(y 1)) + EuclideanSpace.single 1 (y 0)

def rotatingProfileResidual (α a ν : ℝ) (U : Space → Space) (P : Space → ℝ) (y : Space) :
    Space :=
  (1 - 1 / (2 * α)) • U y + (1 / (2 * α)) • fderiv ℝ U y y
    + a • (fderiv ℝ U y (axialTurn y) - axialTurn (U y))
    + ν • fractionalPowerAt α U y + advectionAt U y + gradientAt P y

def RotatingFractionalProfileExists (α : ℝ) : Prop :=
  ∃ (U : Space → Space) (P : Space → ℝ) (a ν : ℝ), 0 < ν ∧
    ContDiff ℝ ∞ U ∧ ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ (fractionalPowerAt α U) ∧
    (∀ y, rotatingProfileResidual α a ν U P y = 0) ∧
    (∀ y, divergenceAt U y = 0) ∧
    (∃ y, U y ≠ 0) ∧
    ∀ j : ℕ, ∃ C : ℝ, ∀ y : Space,
      ‖iteratedFDeriv ℝ j U y‖ ≤ C * (1 + ‖y‖) ^ (-(2 * α - 1 + j)) ∧
      ‖iteratedFDeriv ℝ (j + 1) P y‖ ≤ C * (1 + ‖y‖) ^ (-(4 * α - 1 + j)) ∧
      ‖iteratedFDeriv ℝ j (fractionalPowerAt α U) y‖ ≤ C * (1 + ‖y‖) ^ (-(4 * α - 1 + j))

end Breakdown
end
end

/- Breakdown.Held.Statements -/
section

open Matrix

noncomputable section

namespace Breakdown.Held

def testSet {k : ℕ} (Ja : Finset (Fin k)) (rad s : Fin k → ℝ) (εs : ℝ) : Set (Fin k → ℝ) :=
  {p | (∀ j ∈ Ja, |p j| ≤ rad j) ∧ ∑ j ∈ Jaᶜ, (s j * p j) ^ 2 ≤ εs ^ 2}

def TestSetZeroStatement : Prop :=
  ∀ {k : ℕ} (Ja : Finset (Fin k)) (rad s : Fin k → ℝ) (εs : ℝ) (U : Matrix (Fin k) (Fin k) ℝ)
    (Φ : (Fin k → ℝ) → Fin k → ℝ),
    (∀ j ∈ Ja, 0 ≤ rad j) → 0 ≤ εs → (∀ j, s j ≠ 0) → IsUnit U.det →
    ContinuousOn Φ (testSet Ja rad s εs) →
    (∀ p ∈ testSet Ja rad s εs, ∀ j ∈ Ja, |(Uᵀ *ᵥ Φ p) j - s j * p j| ≤ |s j| * rad j) →
    (∀ p ∈ testSet Ja rad s εs, ∑ j ∈ Jaᶜ, ((Uᵀ *ᵥ Φ p) j - s j * p j) ^ 2 ≤ εs ^ 2) →
    ∃ p ∈ testSet Ja rad s εs, Φ p = 0

def ConvexCompactFixedPointStatement : Prop :=
  ∀ {k : ℕ} (K : Set (Fin k → ℝ)), Convex ℝ K → IsCompact K → K.Nonempty →
    ∀ f : (Fin k → ℝ) → Fin k → ℝ, ContinuousOn f K → Set.MapsTo f K K → ∃ x ∈ K, f x = x

def AdjointEnclosureStatement : Prop :=
  ∀ {Y V : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [AddCommGroup V] [Module ℝ V]
    {k : ℕ} (E : V → ℝ) (L : V →ₗ[ℝ] Y) (Q : V → Y) (b : Fin k → Y) (pin : V →ₗ[ℝ] Fin k → ℝ)
    (ζ : Y) (c : Fin k → ℝ) (u₀ : Fin k → ℝ) (δ l μ r : ℝ),
    (∀ v, 0 ≤ E v) → 0 < μ → 0 ≤ δ → 0 ≤ l →
    (∀ v, |inner ℝ (L v) ζ - ∑ j, c j * pin v j| ≤ δ * Real.sqrt (E v)) →
    ∀ (u : V) (κ : Fin k → ℝ) (R : Y), |inner ℝ (Q u) ζ| ≤ l * E u →
    L u + ∑ j, κ j • b j + Q u = -R →
    Real.sqrt (E u + μ ^ 2 * ∑ j, κ j ^ 2) ≤ r →
    |∑ j, u₀ j * κ j + inner ℝ R ζ + ∑ j, c j * pin u j| ≤
      l * r ^ 2 + r * Real.sqrt (δ ^ 2 + (∑ j, (inner ℝ (b j) ζ - u₀ j) ^ 2) / μ ^ 2)

end Breakdown.Held
end
end

/- Breakdown.FracCert.Defs -/
section

open scoped ContDiff ENNReal
open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace SteadyCert

def entrySq (G : Space →L[ℝ] Space) : ℝ := ∑ i : Fin 3, ‖G (unitVector i)‖ ^ 2

def entryInner (G K : Space →L[ℝ] Space) : ℝ := ∑ i : Fin 3, inner ℝ (G (unitVector i)) (K (unitVector i))

def secondTrace (H : Space →L[ℝ] Space →L[ℝ] Space) : Space := ∑ j : Fin 3, H (unitVector j) (unitVector j)

def turnStep (m : ℕ) (y : Space) : Space :=
  EuclideanSpace.single 0 (Real.cos (2 * Real.pi / m) * y 0 - Real.sin (2 * Real.pi / m) * y 1) +
    EuclideanSpace.single 1 (Real.sin (2 * Real.pi / m) * y 0 + Real.cos (2 * Real.pi / m) * y 1) +
    EuclideanSpace.single 2 (y 2)

def mirror (y : Space) : Space :=
  EuclideanSpace.single 0 (y 0) + EuclideanSpace.single 1 (y 1) + EuclideanSpace.single 2 (-(y 2))

def IsClassField (m : ℕ) (v : Space → Space) : Prop :=
  (∀ᵐ y ∂volume, v (turnStep m y) = turnStep m (v y)) ∧ ∀ᵐ y ∂volume, v (mirror y) = mirror (v y)

def IsClassScalar (m : ℕ) (w : Space → ℝ) : Prop :=
  (∀ y, w (turnStep m y) = w y) ∧ ∀ y, w (mirror y) = w y

def IsTestVectorField (φ : Space → Space) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

def IsTestScalar (φ : Space → ℝ) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

def IsWeakGradientOf (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) : Prop :=
  ∀ φ : Space → ℝ, IsTestScalar φ → ∀ j : Fin 3,
    ∫ y, (fderiv ℝ φ y (unitVector j)) • v y = -∫ y, φ y • G y (unitVector j)

def IsWeakSecondDerivOf (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) :
    Prop :=
  ∀ φ : Space → ℝ, IsTestScalar φ → ∀ i j : Fin 3,
    ∫ y, (fderiv ℝ φ y (unitVector j)) • G y (unitVector i) = -∫ y, φ y • H y (unitVector j) (unitVector i)

def IsLocalSquareIntegrable (f : Space → ℝ) : Prop := ∀ K : Set Space, IsCompact K → IntegrableOn f K

def IsGradientField (Q : Space → Space) : Prop :=
  ∃ q : Space → ℝ, IsLocalSquareIntegrable (fun y => q y ^ 2) ∧ IsLocalSquareIntegrable (fun y => ‖Q y‖ ^ 2) ∧
    AEStronglyMeasurable Q volume ∧
    ∀ φ : Space → ℝ, IsTestScalar φ → ∀ j : Fin 3,
      ∫ y, fderiv ℝ φ y (unitVector j) * q y = -∫ y, φ y * inner ℝ (Q y) (unitVector j)

def IsSolenoidalL2 (ζ : Space → Space) : Prop :=
  MemLp ζ 2 volume ∧ ∀ φ : Space → ℝ, IsTestScalar φ → ∫ y, inner ℝ (ζ y) (gradientAt φ y) = 0

def l2Norm (F : Space → Space) : ℝ := Real.sqrt (∫ y, ‖F y‖ ^ 2)

def l2Pair (F E : Space → Space) : ℝ := ∫ y, inner ℝ (F y) (E y)

def projectedNorm (F : Space → Space) : ℝ :=
  sInf {r | ∃ Q, IsGradientField Q ∧ MemLp (fun y => F y + Q y) 2 volume ∧ r = l2Norm (fun y => F y + Q y)}

structure IsSecondOrderField (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) : Prop where
  measurable_velocity : AEStronglyMeasurable v volume
  measurable_gradient : AEStronglyMeasurable G volume
  measurable_second : AEStronglyMeasurable H volume
  velocity_six : MemLp v 6 volume
  gradient_two : Integrable (fun y => entrySq (G y))
  second_two : Integrable (fun y => ∑ i : Fin 3, ∑ j : Fin 3, ‖H y (unitVector i) (unitVector j)‖ ^ 2)
  weak_gradient : IsWeakGradientOf v G
  weak_second : IsWeakSecondDerivOf G H
  divergence : ∀ᵐ y ∂volume, ∑ i : Fin 3, inner ℝ (G y (unitVector i)) (unitVector i) = 0
  symmetric : IsClassField m v

def IsWeakFractionalPower (α : ℝ) (v P : Space → Space) : Prop :=
  MemLp P 2 volume ∧ ∀ φ : Space → Space, IsTestVectorField φ →
    ∫ y, inner ℝ (P y) (φ y) = ∫ y, inner ℝ (v y) (fractionalPowerAt α φ y)

def driftField (α a : ℝ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (y : Space) : Space :=
  (1 - 1 / (2 * α)) • v y + (1 / (2 * α)) • G y y + a • (G y (axialTurn y) - axialTurn (v y))

def weightedEnergy (wt : Space → ℝ) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) : ℝ :=
  (∫ y, ‖secondTrace (H y)‖ ^ 2) + ∫ y, wt y * entrySq (G y)

def sizeNorm (μ : ℝ) {k : ℕ} (wt : Space → ℝ) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (κ : Fin k → ℝ) : ℝ :=
  Real.sqrt (weightedEnergy wt G H + μ ^ 2 * ∑ i, κ i ^ 2)

def pinValue (χ : Space → (Space →L[ℝ] Space)) (G : Space → (Space →L[ℝ] Space)) : ℝ :=
  ∫ y, entryInner (G y) (χ y)

def vecNorm {k : ℕ} (x : Fin k → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)

def symProduct (W : Space → Space) (DW : Space → (Space →L[ℝ] Space)) (v : Space → Space)
    (G : Space → (Space →L[ℝ] Space)) (y : Space) : Space :=
  (1 / 2 : ℝ) • (G y (W y) + DW y (v y))

def rowSize {N : ℕ} (e : Fin N → Space → Space) (τw : Fin N → ℝ) (F : Space → Space) : ℝ :=
  Real.sqrt (∑ i, τw i * (l2Pair F (e i)) ^ 2)

def rowSeminorm {N : ℕ} (e : Fin N → Space → Space) (τw : Fin N → ℝ) (F : Space → Space) : ℝ :=
  sInf {r | ∃ Q, IsGradientField Q ∧ r = rowSize e τw (fun y => F y + Q y)}

def boundConst (sc th cp t x y z : ℝ) : ℝ :=
  (cp ^ (-(1 / 2 : ℝ))) * ((1 / 2) * ((sc * x + 2 * th * y) / (1 - th ^ 2)) +
    Real.sqrt ((1 / 4) * ((sc * x + 2 * th * y) / (1 - th ^ 2)) ^ 2 + (y ^ 2 + t * z ^ 2) / (1 - th ^ 2)))

def radiusOf (KN L ρ : ℝ) : ℝ := 2 * ρ / (1 + Real.sqrt (1 - 4 * KN * L * ρ))

def box {k : ℕ} (rad : Fin k → ℝ) : Set (Fin k → ℝ) := {p | ∀ i, |p i| ≤ rad i}

def negSecondTrace (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (y : Space) : Space := -secondTrace (H y)

structure FracCertData (k N : ℕ) where
  order : ℕ
  splitVisc : ℝ
  coercivity : ℝ
  reducedCoercivity : ℝ
  pinWeight : ℝ
  rowMax : ℝ
  multiplierScale : ℝ
  weight : Space → ℝ
  weightMin : ℝ
  weightMax : ℝ
  radius : Fin k → ℝ
  activeSet : Finset (Fin k)
  slope : Fin k → ℝ
  ellipsoidRadius : ℝ
  frame : Matrix (Fin k) (Fin k) ℝ
  frameDefect : ℝ
  rotationRate : (Fin k → ℝ) → ℝ
  multiplier : (Fin k → ℝ) → Fin k → ℝ
  profile : (Fin k → ℝ) → Space → Space
  profileSecond : (Fin k → ℝ) → Space → (Space →L[ℝ] Space →L[ℝ] Space)
  profilePower : (Fin k → ℝ) → Space → Space
  actuator : Fin k → Space → Space
  pin : Fin k → Space → (Space →L[ℝ] Space)
  smoothPin : Fin k → Space → (Space →L[ℝ] Space)
  pinGap : ℝ
  row : Fin N → Space → Space
  rowWeight : Fin N → ℝ
  modelForm : (Fin k → ℝ) → (Space → Space) → (Fin k → ℝ) → ℝ
  modelField : (Fin k → ℝ) → (Space → Space) → (Fin k → ℝ) → Space → Space
  modelPin : (Fin k → ℝ) → (Space → Space) → Fin k → ℝ
  potLoss : ℝ
  rowLoss : ℝ
  pinLoss : ℝ
  lowLoss : ℝ
  formScale : ℝ
  splitBound : ℝ
  productConst : ℝ
  defectBound : ℝ
  defectRowBound : ℝ
  sizeBound : ℝ
  adjoint : Fin k → (Fin k → ℝ) → Space → Space
  adjointSharp : Fin k → (Fin k → ℝ) → Space → Space
  adjointPin : Fin k → (Fin k → ℝ) → Fin k → ℝ
  adjointLocal : Fin k → (Fin k → ℝ) → ℝ
  adjointSpread : Fin k → (Fin k → ℝ) → ℝ
  adjointQuad : Fin k → (Fin k → ℝ) → ℝ

namespace FracCertData

variable {k N : ℕ} (d : FracCertData k N)

def gradProfile (p : Fin k → ℝ) : Space → (Space →L[ℝ] Space) := fun y => fderiv ℝ (d.profile p) y

def localField (α : ℝ) (p : Fin k → ℝ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (κ : Fin k → ℝ) (y : Space) : Space :=
  driftField α (d.rotationRate p) v G y - d.splitVisc • secondTrace (H y)
    + (2 : ℝ) • symProduct (d.profile p) (d.gradProfile p) v G y + ∑ i, κ i • d.actuator i y

def splitField (P : Space → Space) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (y : Space) : Space :=
  P y + d.splitVisc • secondTrace (H y)

def energy (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) : ℝ :=
  weightedEnergy d.weight G H

def size (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (κ : Fin k → ℝ) : ℝ :=
  sizeNorm d.multiplierScale d.weight G H κ

def splitEnergy (P : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) : ℝ :=
  Real.sqrt (l2Pair (d.splitField P H) (negSecondTrace H) +
    d.reducedCoercivity * ((∫ y, ‖secondTrace (H y)‖ ^ 2) + d.weightMin * ∫ y, entrySq (G y)))

def pins (G : Space → (Space →L[ℝ] Space)) : Fin k → ℝ := fun i => pinValue (d.pin i) G

def defect (α : ℝ) (p : Fin k → ℝ) (y : Space) : Space :=
  driftField α (d.rotationRate p) (d.profile p) (d.gradProfile p) y + d.profilePower p y
    + d.gradProfile p y (d.profile p y) + ∑ i, d.multiplier p i • d.actuator i y

def rows (F : Space → Space) : ℝ := rowSize d.row d.rowWeight F

def rowsModGrad (F : Space → Space) : ℝ := rowSeminorm d.row d.rowWeight F

def reducedGap : ℝ := d.reducedCoercivity - d.lowLoss

def contraction : ℝ :=
  Real.sqrt ((d.splitBound + d.rowLoss / Real.sqrt d.reducedGap) ^ 2
    + d.pinWeight * d.pinLoss ^ 2 / d.reducedGap)

def boundFn (x y z : ℝ) : ℝ := boundConst d.formScale d.contraction d.reducedGap d.pinWeight x y z

def rowConst : ℝ := d.boundFn 1 (Real.sqrt d.rowMax) 0

def heldRadius : ℝ := radiusOf d.rowConst d.productConst d.sizeBound

def testBox : Set (Fin k → ℝ) := Held.testSet d.activeSet d.radius d.slope d.ellipsoidRadius

def adjointError (j : Fin k) (p : Fin k → ℝ) : Fin k → ℝ :=
  fun l => l2Pair (d.actuator l) (d.adjoint j p) - d.frame l j

def adjustedMultiplier (α : ℝ) (p : Fin k → ℝ) (j : Fin k) : ℝ :=
  (d.frameᵀ *ᵥ d.multiplier p) j - l2Pair (d.defect α p) (d.adjoint j p) - d.slope j * p j

end FracCertData

structure IsFracCert (α : ℝ) {k N : ℕ} (d : FracCertData k N) : Prop where
  order_ge : 3 ≤ d.order
  coercivity_pos : 0 < d.coercivity
  coercivity_lt : d.coercivity < d.splitVisc
  pinWeight_pos : 0 < d.pinWeight
  rowMax_pos : 0 < d.rowMax
  multiplierScale_pos : 0 < d.multiplierScale
  weight_measurable : Measurable d.weight
  weightMin_pos : 0 < d.weightMin
  weight_lower : ∀ y, d.weightMin ≤ d.weight y
  weight_upper : ∀ y, d.weight y ≤ d.weightMax
  weight_class : IsClassScalar d.order d.weight
  radius_nonneg : ∀ j, 0 ≤ d.radius j
  slope_ne_zero : ∀ j, d.slope j ≠ 0
  ellipsoidRadius_nonneg : 0 ≤ d.ellipsoidRadius
  ellipsoid_le : ∀ j ∉ d.activeSet, d.ellipsoidRadius ≤ |d.slope j| * d.radius j
  frame_near : ∀ z : Fin k → ℝ, |∑ j, (d.frame *ᵥ z) j ^ 2 - ∑ j, z j ^ 2| ≤ d.frameDefect * ∑ j, z j ^ 2
  frameDefect_lt : d.frameDefect < 1
  rotationRate_continuous : ContinuousOn d.rotationRate (box d.radius)
  multiplier_continuous : ContinuousOn d.multiplier (box d.radius)
  profile_smooth : ∀ p ∈ box d.radius, ContDiff ℝ 1 (d.profile p)
  profile_second : ∀ p ∈ box d.radius, IsWeakSecondDerivOf (d.gradProfile p) (d.profileSecond p) ∧
    AEStronglyMeasurable (d.profileSecond p) volume
  profile_divergence : ∀ p ∈ box d.radius, ∀ y, divergenceAt (d.profile p) y = 0
  profile_class : ∀ p ∈ box d.radius, IsClassField d.order (d.profile p)
  profile_bounds : ∃ C : ℝ, ∀ p ∈ box d.radius, ∀ y,
    ‖d.profile p y‖ ≤ C * (1 + ‖y‖) ^ (-(1 : ℝ)) ∧ ‖d.gradProfile p y‖ ≤ C * (1 + ‖y‖) ^ (-(2 : ℝ)) ∧
      (∀ᵐ z ∂volume, ‖d.profileSecond p z‖ ≤ C * (1 + ‖z‖) ^ (-(3 : ℝ)))
  profile_drift : ∀ p ∈ box d.radius,
    MemLp (driftField α (d.rotationRate p) (d.profile p) (d.gradProfile p)) 2 volume
  profile_power : ∀ p ∈ box d.radius, IsWeakFractionalPower α (d.profile p) (d.profilePower p)
  profile_continuous : ∀ p ∈ box d.radius, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ p' ∈ box d.radius,
    dist p' p < δ → ∫ y, entrySq (d.gradProfile p' y - d.gradProfile p y) < ε
  actuator_two : ∀ i, MemLp (d.actuator i) 2 volume
  actuator_class : ∀ i, IsClassField d.order (d.actuator i)
  pin_measurable : ∀ i, AEStronglyMeasurable (d.pin i) volume ∧ AEStronglyMeasurable (d.smoothPin i) volume
  pin_two : ∀ i, Integrable (fun y => entrySq (d.pin i y)) ∧ Integrable (fun y => entrySq (d.smoothPin i y))
  pinGap_bound : ∑ l, ∫ y, entrySq (d.smoothPin l y - d.pin l y) ≤ d.pinGap ^ 2
  pinGap_nonneg : 0 ≤ d.pinGap
  row_two : ∀ a, MemLp (d.row a) 2 volume
  row_orthonormal : ∀ a b, l2Pair (d.row a) (d.row b) = if a = b then 1 else 0
  row_support : ∀ a, ∃ R : ℝ, ∀ y, R < ‖y‖ → d.row a y = 0
  row_class : ∀ a, IsClassField d.order (d.row a)
  rowWeight_pos : ∀ a, 0 < d.rowWeight a
  rowWeight_le : ∀ a, d.rowWeight a ≤ d.rowMax
  model_regular : ∀ p ∈ box d.radius, ∀ v G H, IsSecondOrderField d.order v G H → ∀ κ : Fin k → ℝ,
    AEStronglyMeasurable (d.modelField p v κ) volume ∧
      IsLocalSquareIntegrable (fun y => ‖d.modelField p v κ y‖ ^ 2)
  model_lower : ∀ p ∈ box d.radius, ∀ v G H, IsSecondOrderField d.order v G H → ∀ κ : Fin k → ℝ,
    ∀ Q, IsGradientField Q →
      d.coercivity * d.size G H κ ^ 2 ≤ d.modelForm p v κ + d.rows (fun y => d.modelField p v κ y + Q y) ^ 2
        + d.pinWeight * ∑ i, d.modelPin p v i ^ 2
  model_form : ∀ p ∈ box d.radius, ∀ v G H, IsSecondOrderField d.order v G H → ∀ P,
    IsWeakFractionalPower α v P → MemLp (driftField α (d.rotationRate p) v G) 2 volume → ∀ κ : Fin k → ℝ,
      d.modelForm p v κ - d.potLoss * d.size G H κ ^ 2 ≤ l2Pair (d.localField α p v G H κ) (negSecondTrace H)
  model_field : ∀ p ∈ box d.radius, ∀ v G H, IsSecondOrderField d.order v G H → ∀ P,
    IsWeakFractionalPower α v P → MemLp (driftField α (d.rotationRate p) v G) 2 volume → ∀ κ : Fin k → ℝ,
      ∃ Q, IsGradientField Q ∧
        d.rows (fun y => d.localField α p v G H κ y - d.modelField p v κ y + Q y) ≤ d.rowLoss * d.size G H κ
  model_pin : ∀ p ∈ box d.radius, ∀ v G H, IsSecondOrderField d.order v G H → ∀ P,
    IsWeakFractionalPower α v P → MemLp (driftField α (d.rotationRate p) v G) 2 volume → ∀ κ : Fin k → ℝ,
      vecNorm (fun i => d.modelPin p v i - d.pins G i) ≤ d.pinLoss * d.size G H κ
  losses_nonneg : 0 ≤ d.potLoss ∧ 0 ≤ d.rowLoss ∧ 0 ≤ d.pinLoss
  reduced_pos : 0 < d.reducedCoercivity
  reduced_le : d.reducedCoercivity ≤ d.coercivity - d.potLoss
  lowLoss_bound : ∀ κ₀ : ℝ, 0 < κ₀ →
    max (d.splitVisc - κ₀ ^ (2 * (α - 1))) 0 ≤ d.lowLoss * (1 + d.weightMin / κ₀ ^ 2)
  reducedGap_pos : 0 < d.reducedGap
  formScale_nonneg : 0 ≤ d.formScale
  formScale_bound : ∀ κ₀ : ℝ, 0 < κ₀ →
    1 ≤ d.formScale ^ 2 * (κ₀ ^ (2 * (α - 1)) - d.splitVisc + d.reducedCoercivity * (1 + d.weightMin / κ₀ ^ 2))
  splitBound_nonneg : 0 ≤ d.splitBound
  split_rows : ∀ v G H, IsSecondOrderField d.order v G H → ∀ P, IsWeakFractionalPower α v P →
    d.rows (d.splitField P H) ≤ d.splitBound * d.splitEnergy P G H
  contraction_lt : d.contraction < 1
  productConst_nonneg : 0 ≤ d.productConst
  productConst_bound : ∀ u Gu Hu, IsSecondOrderField d.order u Gu Hu → ∀ w Gw Hw, IsSecondOrderField d.order w Gw Hw →
    l2Norm (symProduct u Gu w Gw) ≤ d.productConst * Real.sqrt (d.energy Gu Hu) * Real.sqrt (d.energy Gw Hw)
  defect_norm : ∀ p ∈ box d.radius, projectedNorm (d.defect α p) ≤ d.defectBound
  defect_rows : ∀ p ∈ box d.radius, d.rowsModGrad (d.defect α p) ≤ d.defectRowBound
  size_ge : d.boundFn d.defectBound d.defectRowBound 0 ≤ d.sizeBound
  size_small : 4 * d.rowConst * d.productConst * d.sizeBound < 1
  adjoint_solenoidal : ∀ j ∈ d.activeSet, ∀ p ∈ box d.radius, IsSolenoidalL2 (d.adjoint j p) ∧
    IsClassField d.order (d.adjoint j p) ∧ MemLp (d.adjointSharp j p) 2 volume
  adjoint_local : ∀ j ∈ d.activeSet, ∀ p ∈ box d.radius, ∀ v G H, IsSecondOrderField d.order v G H → ∀ P,
    IsWeakFractionalPower α v P → MemLp (driftField α (d.rotationRate p) v G) 2 volume →
      |l2Pair (d.localField α p v G H 0) (d.adjoint j p) + l2Pair (negSecondTrace H) (d.adjointSharp j p)
        - ∑ l, d.adjointPin j p l * pinValue (d.smoothPin l) G| ≤ d.adjointLocal j p * Real.sqrt (d.energy G H)
  adjoint_spread : ∀ j ∈ d.activeSet, ∀ p ∈ box d.radius, ∀ v G H, IsSecondOrderField d.order v G H → ∀ P,
    IsWeakFractionalPower α v P →
      |l2Pair (d.splitField P H) (d.adjoint j p) - l2Pair (negSecondTrace H) (d.adjointSharp j p)|
        ≤ d.adjointSpread j p * Real.sqrt (d.energy G H)
  adjointQuad_nonneg : ∀ j ∈ d.activeSet, ∀ p ∈ box d.radius, 0 ≤ d.adjointQuad j p
  adjoint_quad : ∀ j ∈ d.activeSet, ∀ p ∈ box d.radius, ∀ u G H, IsSecondOrderField d.order u G H →
    |l2Pair (fun y => G y (u y)) (d.adjoint j p)| ≤ d.adjointQuad j p * d.energy G H
  active_inclusion : ∀ j ∈ d.activeSet, ∀ p ∈ box d.radius, ∀ p' ∈ d.testBox,
    d.adjointQuad j p * d.heldRadius ^ 2 + d.heldRadius * Real.sqrt ((d.adjointLocal j p + d.adjointSpread j p
      + vecNorm (d.adjointPin j p) * d.pinGap / Real.sqrt d.weightMin) ^ 2
      + vecNorm (d.adjointError j p) ^ 2 / d.multiplierScale ^ 2) + |d.adjustedMultiplier α p' j|
      ≤ |d.slope j| * d.radius j
  stiff_inclusion : ∀ p' ∈ d.testBox, Real.sqrt (1 + d.frameDefect) * d.heldRadius / d.multiplierScale +
    Real.sqrt (∑ j ∈ d.activeSetᶜ, ((d.frameᵀ *ᵥ d.multiplier p') j - d.slope j * p' j) ^ 2) ≤ d.ellipsoidRadius
  nontrivial : ∀ p ∈ box d.radius, d.heldRadius / Real.sqrt d.weightMin < Real.sqrt (∫ y, entrySq (d.gradProfile p y))

def FracCertificateHypothesis (α : ℝ) : Prop := ∃ (k N : ℕ) (d : FracCertData k N), IsFracCert α d

end SteadyCert

end Breakdown
end
end

/- Breakdown.FracCell.StatementDefs -/
section

noncomputable section

namespace Breakdown

end Breakdown

end

section

open scoped ContDiff ENNReal

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

open SteadyCert

def permSign (i j l : Fin 3) : ℝ :=
  if (i.val, j.val, l.val) = (0, 1, 2) ∨ (i.val, j.val, l.val) = (1, 2, 0) ∨ (i.val, j.val, l.val) = (2, 0, 1) then 1
  else if (i.val, j.val, l.val) = (0, 2, 1) ∨ (i.val, j.val, l.val) = (2, 1, 0) ∨ (i.val, j.val, l.val) = (1, 0, 2) then -1
  else 0

def entry (M : Space →L[ℝ] Space) (a b : Fin 3) : ℝ := M (unitVector b) a

def curlOf (M : Space →L[ℝ] Space) : Space :=
  ∑ i : Fin 3, (∑ j : Fin 3, ∑ l : Fin 3, permSign i j l * entry M l j) • unitVector i

def crossVec (a b : Space) : Space :=
  EuclideanSpace.single 0 (a 1 * b 2 - a 2 * b 1) + EuclideanSpace.single 1 (a 2 * b 0 - a 0 * b 2) +
    EuclideanSpace.single 2 (a 0 * b 1 - a 1 * b 0)

def symPart (M : Space →L[ℝ] Space) : Space →L[ℝ] Space := (1 / 2 : ℝ) • (M + ContinuousLinearMap.adjoint M)

def curlGradMatrix (H : Space →L[ℝ] Space →L[ℝ] Space) : Space →L[ℝ] Space :=
  ∑ j : Fin 3, ∑ l : Fin 3,
    (∑ b : Fin 3, ∑ q : Fin 3, permSign j b q * H (unitVector l) (unitVector b) q)
      • ((innerSL ℝ (unitVector l)).smulRight (unitVector j))

def ratioFn (lam x : ℝ) : ℝ := x / (lam + x)

structure FracCellData (k N : ℕ) extends FracCertData k N where
  innerWeight : ℝ
  curlWeight : ℝ
  cellRegion : Set Space
  cellWeight : Space → ℝ
  centre : Space → Space
  centreSecond : Space → (Space →L[ℝ] Space →L[ℝ] Space)
  modelVelocity : Space → Space
  modelCurl : Space → Space
  modelStrain : Space → (Space →L[ℝ] Space)
  modelCurlGrad : Space → (Space →L[ℝ] Space)
  modelRate : ℝ
  modelActuator : Fin k → Space → Space
  modelActuatorGrad : Fin k → Space → (Space →L[ℝ] Space)
  modelPinField : Fin k → Space → (Space →L[ℝ] Space)
  actuatorGrad : Fin k → Space → (Space →L[ℝ] Space)
  centreLoss : ℝ
  rateLoss : ℝ
  strainLoss : ℝ
  curlGradLoss : ℝ
  velocityLoss : ℝ
  curlLoss : ℝ
  actuatorGradLoss : ℝ
  actuatorLoss : ℝ
  pinFieldLoss : ℝ
  blockIndex : Fin N → ℕ
  spectralBound : ℕ → ℝ → ℝ
  baseCoef : ℝ
  levelCount : ℕ
  levelCoef : Fin levelCount → ℝ
  levelRate : Fin levelCount → ℝ
  cutoff : ℝ
  tailConst : ℝ

namespace FracCellData

variable {k N : ℕ} (c : FracCellData k N)

def centreGrad : Space → (Space →L[ℝ] Space) := fun y => fderiv ℝ c.centre y

def centreCurl (y : Space) : Space := curlOf (c.centreGrad y)

def centreStrain (y : Space) : Space →L[ℝ] Space := symPart (c.centreGrad y)

def centreCurlGrad (y : Space) : Space →L[ℝ] Space := curlGradMatrix (c.centreSecond y)

def strainError (y : Space) : Space →L[ℝ] Space := c.centreStrain y - c.modelStrain y

def curlGradError (y : Space) : Space →L[ℝ] Space := c.centreCurlGrad y - c.modelCurlGrad y

def velocityError (y : Space) : Space := Set.indicator c.cellRegion (fun z => c.centre z - c.modelVelocity z) y

def curlError (y : Space) : Space := Set.indicator c.cellRegion (fun z => c.centreCurl z - c.modelCurl z) y

def gapSymbol (α x : ℝ) : ℝ := x ^ (α - 1) - c.splitVisc

def fullSymbol (α x : ℝ) : ℝ := c.gapSymbol α x + c.reducedCoercivity * (1 + c.weightMin / x)

def ratioSymbol (α x : ℝ) : ℝ := c.gapSymbol α x ^ 2 / c.fullSymbol α x

def levelSum (x : ℝ) : ℝ := c.baseCoef + ∑ i, c.levelCoef i * ratioFn (c.levelRate i) x

end FracCellData

end CellCert

end Breakdown

end
end

section

open Matrix

noncomputable section

namespace Breakdown.CellCert.Finite

def quadValue {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := x ⬝ᵥ (M *ᵥ x)

def IsPositiveOn {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (P : Submodule ℝ (ι → ℝ)) : Prop :=
  ∀ y ∈ P, y ≠ 0 → 0 < quadValue M y

structure TreeCertificate (a b : ℕ) where
  Cell : Type
  cellFintype : Fintype Cell
  Node : Type
  nodeFintype : Fintype Node
  cellForm : Cell → Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℝ
  cellNode : Cell → Node
  parent : Node → Option Node
  rank : Node → ℕ
  eliminated : Node → Finset (Fin a)
  front : Node → Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℝ
  root : Node
  globalForm : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℝ

namespace TreeCertificate

variable {a b : ℕ} (T : TreeCertificate a b)

open Classical in
def nodeInput (ν : T.Node) : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℝ :=
  haveI := T.cellFintype; haveI := T.nodeFintype
  (∑ c ∈ Finset.univ.filter (fun c => T.cellNode c = ν), T.cellForm c)
    + ∑ μ ∈ Finset.univ.filter (fun μ => T.parent μ = some ν), T.front μ

def IsEliminatedSomewhere (i : Fin a) : Prop := ∃ ν, i ∈ T.eliminated ν

def rootSpace : Submodule ℝ (Fin a ⊕ Fin b → ℝ) where
  carrier := {x | ∀ i, T.IsEliminatedSomewhere i → x (Sum.inl i) = 0}
  add_mem' := by
    intro x y hx hy i hi
    simp [hx i hi, hy i hi]
  zero_mem' := by
    intro i _
    rfl
  smul_mem' := by
    intro c x hx i hi
    simp [hx i hi]

end TreeCertificate

structure IsTreeCertificate {a b : ℕ} (T : TreeCertificate a b) : Prop where
  cell_symm : ∀ c, (T.cellForm c)ᵀ = T.cellForm c
  front_symm : ∀ ν, (T.front ν)ᵀ = T.front ν
  parent_rank : ∀ ν μ, T.parent ν = some μ → T.rank ν < T.rank μ
  root_parent : T.parent T.root = none
  only_root : ∀ ν, T.parent ν = none → ν = T.root
  eliminated_disjoint : ∀ ν μ, ν ≠ μ → Disjoint (T.eliminated ν) (T.eliminated μ)
  front_support : ∀ ν (x y : Fin a ⊕ Fin b → ℝ),
    (∀ i, i ∉ T.eliminated ν → x (Sum.inl i) = y (Sum.inl i)) → (∀ j, x (Sum.inr j) = y (Sum.inr j)) →
    quadValue (T.front ν) x = quadValue (T.front ν) y
  node_bound : ∀ ν (x : Fin a ⊕ Fin b → ℝ), quadValue (T.front ν) x ≤ quadValue (T.nodeInput ν) x
  root_independent : ∀ (x y : Fin a ⊕ Fin b → ℝ),
    (∀ i, ¬ T.IsEliminatedSomewhere i → x (Sum.inl i) = y (Sum.inl i)) → (∀ j, x (Sum.inr j) = y (Sum.inr j)) →
    quadValue (T.front T.root + T.globalForm) x = quadValue (T.front T.root + T.globalForm) y
  root_positive : ∃ P : Submodule ℝ (Fin a ⊕ Fin b → ℝ), P ≤ T.rootSpace ∧
    Nat.card {i : Fin a // ¬ T.IsEliminatedSomewhere i} ≤ Module.finrank ℝ P ∧
    IsPositiveOn (T.front T.root + T.globalForm) P

end Breakdown.CellCert.Finite

end
end

section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

namespace Assembly

open SteadyCert _root_.Breakdown.CellCert.Finite

abbrev FieldTuple (k : ℕ) :=
  (Space → Space) × (Space → (Space →L[ℝ] Space)) × (Space → (Space →L[ℝ] Space →L[ℝ] Space)) ×
    (Fin k → ℝ) × (Space → Space)

structure CellSplit (k N : ℕ) where
  cellCount : ℕ
  cell : Fin cellCount → Set Space
  rowCell : Fin N → Fin cellCount
  slots : ℕ
  moment : FieldTuple k → Fin slots → ℝ
  freeMap : Matrix (Fin slots) (Fin k) ℝ
  kappaSlot : Fin k → Fin slots
  cellMatrix : Fin cellCount → Matrix (Fin slots ⊕ Fin k) (Fin slots ⊕ Fin k) ℝ
  delayCount : ℕ
  delayForm : Fin delayCount → Matrix (Fin slots ⊕ Fin k) (Fin slots ⊕ Fin k) ℝ

namespace CellSplit

variable {k N : ℕ} (c : FracCellData k N) (S : CellSplit k N)

def globalMatrix : Matrix (Fin S.slots ⊕ Fin k) (Fin S.slots ⊕ Fin k) ℝ :=
  Matrix.diagonal (Sum.elim
    (fun j => if ∃ i, S.kappaSlot i = j then -(c.coercivity * c.multiplierScale ^ 2) else 0)
    (fun _ => -(1 / c.pinWeight)))

end CellSplit

end Assembly

end CellCert

end Breakdown

end
end

section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace Exterior

open SteadyCert Assembly

def traceFreeConst : ℝ := Real.sqrt (7 / 2)

structure ExteriorData where
  radius : Space → ℝ
  radiusMin : ℝ
  radiusMax : ℝ
  strainBound : Space → ℝ
  meanCurlGradBound : Space → ℝ
  waveCurlGradBound : Space → ℝ
  splitLength : Space → ℝ
  coefLower : ℝ
  weightedWave : ℝ
  weightedMean : ℝ

namespace ExteriorData

variable {k N : ℕ} (c : FracCellData k N) (e : ExteriorData)

def gradientCoef (α : ℝ) (y : Space) : ℝ :=
  c.curlWeight - c.coercivity * c.weight y - (traceFreeConst / 2) * e.waveCurlGradBound y * e.splitLength y
    + 2 * min (1 - 3 / (4 * α) - c.curlWeight - e.strainBound y) 0

end ExteriorData

end Exterior

end CellCert

end Breakdown

end
end

section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly

def cylRadius (y : Space) : ℝ := Real.sqrt (y 0 ^ 2 + y 1 ^ 2)

def cylHeight (y : Space) : ℝ := y 2

def cylPoint (r θ z : ℝ) : Space :=
  EuclideanSpace.single 0 (r * Real.cos θ) + EuclideanSpace.single 1 (r * Real.sin θ) + EuclideanSpace.single 2 z

def radialUnit (θ : ℝ) : Space := EuclideanSpace.single 0 (Real.cos θ) + EuclideanSpace.single 1 (Real.sin θ)

def angularUnit (θ : ℝ) : Space := EuclideanSpace.single 0 (-Real.sin θ) + EuclideanSpace.single 1 (Real.cos θ)

def axialUnit : Space := EuclideanSpace.single 2 1

def frameVec (θ : ℝ) (u : Space) : Fin 3 → ℝ :=
  ![inner ℝ u (radialUnit θ), inner ℝ u (angularUnit θ), inner ℝ u axialUnit]

def frameMat (θ : ℝ) (M : Space →L[ℝ] Space) : Fin 3 → Fin 3 → ℝ :=
  fun a b => inner ℝ (M (![radialUnit θ, angularUnit θ, axialUnit] b)) (![radialUnit θ, angularUnit θ, axialUnit] a)

def azimuth (m : ℕ) (n : ℤ) : ℝ := (n : ℝ) * m

def modeVec (m : ℕ) (n : ℤ) (v : Space → Space) (r z : ℝ) : Fin 3 → ℂ :=
  fun a => (1 / (2 * Real.pi) : ℂ) *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) * (frameVec θ (v (cylPoint r θ z)) a : ℂ)

def modeMat (m : ℕ) (n : ℤ) (G : Space → (Space →L[ℝ] Space)) (r z : ℝ) : Fin 3 → Fin 3 → ℂ :=
  fun a b => (1 / (2 * Real.pi) : ℂ) *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) * (frameMat θ (G (cylPoint r θ z)) a b : ℂ)

structure CellBox where
  r₁ : ℝ
  r₂ : ℝ
  z₁ : ℝ
  z₂ : ℝ

namespace CellBox

variable (K : CellBox)

def IsAxis : Prop := K.r₁ = 0

def rect : Set (ℝ × ℝ) := Set.Icc K.r₁ K.r₂ ×ˢ Set.Icc K.z₁ K.z₂

def solid : Set Space :=
  {y | K.r₁ ≤ cylRadius y ∧ cylRadius y ≤ K.r₂ ∧ K.z₁ ≤ |cylHeight y| ∧ |cylHeight y| ≤ K.z₂}

open Classical in
def lineWeight (r : ℝ) : ℝ := if K.r₁ = 0 then r else 1

def refR (r : ℝ) : ℝ := (2 * r - K.r₁ - K.r₂) / (K.r₂ - K.r₁)

def refZ (z : ℝ) : ℝ := (2 * z - K.z₁ - K.z₂) / (K.z₂ - K.z₁)

end CellBox

structure IsCellBox (K : CellBox) : Prop where
  r_order : 0 ≤ K.r₁ ∧ K.r₁ < K.r₂
  z_order : 0 ≤ K.z₁ ∧ K.z₁ < K.z₂

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

namespace CellBox

variable (K : CellBox)

open Classical in
def innerRadius : ℝ := if K.r₁ = 0 then 1 else K.r₁

def radialDeriv (P : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := deriv (fun r : ℝ => P (r, p.2)) p.1

def heightDeriv (P : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := deriv (fun z : ℝ => P (p.1, z)) p.2

end CellBox

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

def frameUnit (θ : ℝ) : Fin 3 → Space := ![radialUnit θ, angularUnit θ, axialUnit]

def frameThird (θ : ℝ) (H : Space →L[ℝ] Space →L[ℝ] Space) (a b c : Fin 3) : ℝ :=
  inner ℝ (H (frameUnit θ c) (frameUnit θ b)) (frameUnit θ a)

def modeThird (m : ℕ) (n : ℤ) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (a b c : Fin 3) (p : ℝ × ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) *
      (frameThird θ (H (cylPoint p.1 θ p.2)) a b c : ℂ)

def gradMode (m : ℕ) (n : ℤ) (G : Space → (Space →L[ℝ] Space)) (a b : Fin 3) (p : ℝ × ℝ) : ℂ :=
  modeMat m n G p.1 p.2 a b

def curlComp (s : Fin 3 → Fin 3 → ℂ) (i : Fin 3) : ℂ :=
  ∑ j : Fin 3, ∑ l : Fin 3, (CellCert.permSign i j l : ℂ) * s l j

namespace CellBox

variable (K : CellBox)

end CellBox

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

namespace CellBox

variable (K : CellBox)

open Classical in
def angularWeight (n : ℤ) : ℝ :=
  if K.r₁ = 0 then (if n = 0 then 0 else K.r₂⁻¹ ^ 2) else K.r₂⁻¹

end CellBox

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

structure CellBases where
  radialCoef : ℕ → ℕ → ℝ
  heightCoef : ℕ → ℕ → ℝ

namespace CellBases

variable (B : CellBases)

def radialPoly (j : ℕ) (r : ℝ) : ℝ := ∑ i ∈ Finset.range (j + 1), B.radialCoef j i * r ^ i

def heightPoly (l : ℕ) (z : ℝ) : ℝ := ∑ i ∈ Finset.range (l + 1), B.heightCoef l i * z ^ i

def coef (K : CellBox) (F : ℝ × ℝ → ℂ) (j l : ℕ) : ℂ :=
  ∫ p in K.rect, (K.lineWeight p.1 : ℂ) * F p * ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ)

end CellBases

structure IsCellBases (K : CellBox) (B : CellBases) : Prop where
  radial_leading : ∀ j, 0 < B.radialCoef j j
  height_leading : ∀ l, 0 < B.heightCoef l l
  radial_orthonormal : ∀ j j', ∫ r in Set.Icc K.r₁ K.r₂, K.lineWeight r * B.radialPoly j r * B.radialPoly j' r =
    if j = j' then 1 else 0
  height_orthonormal : ∀ l l', ∫ z in Set.Icc K.z₁ K.z₂, B.heightPoly l z * B.heightPoly l' z =
    if l = l' then 1 else 0

def radialEigen (K : CellBox) (j : ℕ) : ℝ :=
  if K.r₁ = 0 then (j : ℝ) * (j + 2) * (2 / (K.r₂ - K.r₁)) ^ 2 else (j : ℝ) * (j + 1) * (2 / (K.r₂ - K.r₁)) ^ 2

def heightEigen (K : CellBox) (l : ℕ) : ℝ := (l : ℝ) * (l + 1) * (2 / (K.z₂ - K.z₁)) ^ 2

def sumSq (s : Fin 3 → Fin 3 → ℂ) : ℝ := ∑ a : Fin 3, ∑ b : Fin 3, ‖s a b‖ ^ 2

def vecSq (v : Fin 3 → ℂ) : ℝ := ∑ a : Fin 3, ‖v a‖ ^ 2

def curlSq (s : Fin 3 → Fin 3 → ℂ) : ℝ := ∑ i : Fin 3, ‖curlComp s i‖ ^ 2

def pairVec (s : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℂ) : Fin 12 → ℂ :=
  fun i => if h : i.val < 9 then s ⟨i.val / 3, by omega⟩ ⟨i.val % 3, Nat.mod_lt _ (by norm_num)⟩
    else v ⟨i.val - 9, by omega⟩

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

structure CellScalars where
  degLow : ℕ
  degHigh : ℕ
  degNear : ℕ
  resolved : Finset ℤ
  band : Finset ℤ
  strainBound : ℝ × ℝ → ℝ
  meanGradBound : ℝ × ℝ → ℝ
  waveGradBound : ℝ × ℝ → ℝ
  splitLength : ℝ
  energyWeight : ℤ → ℝ
  vorticityWeight : ℤ → ℝ
  localMatrix : ℤ → ℝ × ℝ → Matrix (Fin 12) (Fin 12) ℂ
  curlAbsorb : ℤ → ℝ
  strainAbsorb : ℤ → ℝ
  velocityAbsorb : ℤ → ℝ
  tailShift : ℤ → ℝ
  penaltyStrain : ℝ
  penaltyCurl : ℝ
  penaltyVelocity : ℝ
  weightFloor : ℝ
  symWeight : ℤ → ℕ → ℕ → ℝ
  antiWeight : ℤ → ℕ → ℕ → ℝ
  velWeight : ℤ → ℕ → ℕ → ℝ

namespace CellScalars

variable {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars)

def sampleWeight (p : ℝ × ℝ) : ℝ := c.weight (cylPoint p.1 0 p.2)

def rHat (p : ℝ × ℝ) : ℝ := p.1 / K.lineWeight p.1

def tailLam (j l : ℕ) : ℝ := CellBox.innerRadius K * (radialEigen K j + heightEigen K l)

end CellScalars

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

def modeNumber (m : ℕ) (n : ℤ) : ℝ := |azimuth m n|

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

def bracketMat (u : Fin 3 → ℂ) : Fin 3 → Fin 3 → ℂ :=
  fun i l => ∑ j : Fin 3, (CellCert.permSign i l j : ℂ) * u j

def couplingMap (Gm : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℂ) : Fin 3 → Fin 3 → ℂ :=
  fun i l => -bracketMat (fun a => ∑ b : Fin 3, Gm a b * v b) i l
    + (1 / 2 : ℂ) * ∑ q : Fin 3, bracketMat v i q * Gm l q

def entryPairing (s t : Fin 3 → Fin 3 → ℂ) : ℂ := ∑ a : Fin 3, ∑ b : Fin 3, s a b * (starRingEnd ℂ) (t a b)

def waveForm (Sβ Gβ Gmβ : Fin 3 → Fin 3 → ℂ) (s : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℂ)
    (s' : Fin 3 → Fin 3 → ℂ) (v' : Fin 3 → ℂ) : ℂ :=
  -(∑ a : Fin 3, (starRingEnd ℂ) (curlComp s a) * ∑ b : Fin 3, Sβ a b * curlComp s' b)
    + (1 / 2 : ℂ) * entryPairing (couplingMap Gβ v') s + (1 / 2 : ℂ) * entryPairing s' (couplingMap Gmβ v)

structure CellClasses where
  count : ℕ
  modes : Fin count → Finset ℤ
  strainDev : Fin count → ℝ × ℝ → ℝ
  gradDev : Fin count → ℝ × ℝ → ℝ
  velocityDev : Fin count → ℝ × ℝ → ℝ
  curlDev : Fin count → ℝ × ℝ → ℝ
  shareWeight : Fin count → ℝ
  rowWeight : Fin count → ℝ
  resolvedPart : Fin count → Finset ℤ

namespace CellClasses

variable (Cl : CellClasses)

end CellClasses

namespace CellBox

variable (K : CellBox)

end CellBox

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

namespace CellBox

variable (K : CellBox)

end CellBox

namespace CellScalars

variable {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (Cl : CellClasses)

def strainMode (β : ℤ) (p : ℝ × ℝ) : Fin 3 → Fin 3 → ℂ := modeMat c.order β c.modelStrain p.1 p.2

def curlGradMode (β : ℤ) (p : ℝ × ℝ) : Fin 3 → Fin 3 → ℂ := modeMat c.order β c.modelCurlGrad p.1 p.2

end CellScalars

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

def curlAdj (u : Fin 3 → ℂ) : Fin 3 → Fin 3 → ℂ :=
  fun l j => ∑ i : Fin 3, (CellCert.permSign i j l : ℂ) * u i

def couplingAdj (Gm : Fin 3 → Fin 3 → ℂ) (s : Fin 3 → Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun b => ∑ i : Fin 3, ∑ l : Fin 3,
    (-(∑ j : Fin 3, (CellCert.permSign i l j : ℂ) * (starRingEnd ℂ) (Gm j b))
      + (1 / 2 : ℂ) * ∑ q : Fin 3, (CellCert.permSign i q b : ℂ) * (starRingEnd ℂ) (Gm l q)) * s i l

def matVec (S : Fin 3 → Fin 3 → ℂ) (u : Fin 3 → ℂ) : Fin 3 → ℂ := fun a => ∑ b : Fin 3, S a b * u b

def waveActionStrain (Sβ Gβ : Fin 3 → Fin 3 → ℂ) (s' : Fin 3 → Fin 3 → ℂ) (v' : Fin 3 → ℂ) :
    Fin 3 → Fin 3 → ℂ :=
  fun a b => -curlAdj (matVec Sβ (curlComp s')) a b + (1 / 2 : ℂ) * couplingMap Gβ v' a b

def waveActionVelocity (Gmβ : Fin 3 → Fin 3 → ℂ) (s' : Fin 3 → Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun b => (1 / 2 : ℂ) * couplingAdj Gmβ s' b

def splitStrain (U : Fin 12 → ℂ) : Fin 3 → Fin 3 → ℂ := fun a b => U ⟨3 * a.val + b.val, by omega⟩

def splitVelocity (U : Fin 12 → ℂ) : Fin 3 → ℂ := fun a => U ⟨9 + a.val, by omega⟩

def matAct (A : Matrix (Fin 12) (Fin 12) ℂ) (U : Fin 12 → ℂ) : Fin 12 → ℂ := fun i => ∑ j, A i j * U j

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

def turnAdjInv (k : ℝ) (w : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![(1 / (1 - (k : ℂ) ^ 2)) * (-(k : ℂ) * Complex.I * w 0 - w 1),
    (1 / (1 - (k : ℂ) ^ 2)) * (w 0 - (k : ℂ) * Complex.I * w 1),
    w 2 / (-(k : ℂ) * Complex.I)]

def foldVelocity (k r : ℝ) (Ys : Fin 3 → Fin 3 → ℂ) (Yv : Fin 3 → ℂ) : Fin 3 → Fin 3 → ℂ :=
  fun a b => Ys a b + (if b = 1 then (r : ℂ) * turnAdjInv k Yv a else 0)

structure CellRows (N slots k : ℕ) where
  yModes : Finset ℤ
  rowModes : Finset ℤ
  rowSet : Finset (Fin N)
  farShare : ℝ
  multiplierMatrix : Matrix (Fin N) (Fin N) ℝ
  reducerCount : ℕ
  reducer : Matrix (Fin reducerCount) (Fin N) ℝ
  farSupport : Finset (ℤ × Fin 3 × Fin 4 × ℕ × ℕ)
  farKernel : (ℤ × Fin 3 × Fin 4 × ℕ × ℕ) ⊕ (Fin k ⊕ Fin k) → (ℤ × Fin 3 × Fin 4 × ℕ × ℕ) ⊕ (Fin k ⊕ Fin k) → ℂ
  classRowWeight : Fin N → ℝ
  rowModeOf : Fin N → ℤ

namespace CellScalars

variable {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars)

end CellScalars

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

def crossC (a b : Fin 3 → ℂ) : Fin 3 → ℂ := ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

def conjVec3 (a : Fin 3 → ℂ) : Fin 3 → ℂ := fun i => (starRingEnd ℂ) (a i)

def cartOfFrame (θ : ℝ) (w : Fin 3 → ℝ) : Space := ∑ a : Fin 3, w a • frameUnit θ a

def cartOpOfFrame (θ : ℝ) (M : Fin 3 → Fin 3 → ℝ) : Space →L[ℝ] Space :=
  ∑ a : Fin 3, ∑ b : Fin 3, M a b • (innerSL ℝ (frameUnit θ b)).smulRight (frameUnit θ a)

def cylAngle (y : Space) : ℝ := Complex.arg ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I)

namespace CellScalars

variable {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars)

variable {slots : ℕ} (R : CellRows N slots k)

def rowMode (a : Fin N) (n : ℤ) (p : ℝ × ℝ) : Fin 3 → ℂ := modeVec c.order n (c.row a) p.1 p.2

def rowCouplingStrain (a : Fin N) (n' : ℤ) (p : ℝ × ℝ) : Fin 3 → Fin 3 → ℂ := fun i l =>
  ((rHat K p : ℝ) : ℂ) * ∑ n ∈ R.rowModes,
    curlAdj (crossC (conjVec3 (modeVec c.order (n - n') c.modelVelocity p.1 p.2)) (rowMode c a n p)) i l

def rowCouplingVelocity (a : Fin N) (n' : ℤ) (p : ℝ × ℝ) : Fin 3 → ℂ := fun i =>
  ((rHat K p : ℝ) : ℂ) * ∑ n ∈ R.rowModes,
    crossC (rowMode c a n p) (conjVec3 (modeVec c.order (n - n') c.modelCurl p.1 p.2)) i

def rowCouplingFolded (a : Fin N) (n' : ℤ) (p : ℝ × ℝ) : Fin 3 → Fin 3 → ℂ :=
  if n' ∈ S.resolved then rowCouplingStrain c K R a n' p
  else foldVelocity (azimuth c.order n') p.1 (rowCouplingStrain c K R a n' p) (rowCouplingVelocity c K R a n' p)

def sigmaWeightedPair (X Y : Fin 3 → Fin 3 → ℂ) (hs ha : ℝ) : ℂ :=
  entryPairing (fun a b => (Y a b + Y b a) / 2) (fun a b => (X a b + X b a) / 2) / hs
    + entryPairing (fun a b => (Y a b - Y b a) / 2) (fun a b => (X a b - X b a) / 2) / ha

def rowSquare (B : CellBases) (μ : Fin N → ℝ) (sel : ℕ → ℕ → Prop) [DecidableRel sel] : ℝ :=
  (∑ n' ∈ S.resolved ∪ S.band, ∑ j ∈ Finset.range (S.degNear + 1), ∑ l ∈ Finset.range (S.degNear + 1),
    if sel j l ∧ (n' ∉ S.resolved ∨ S.degHigh < max j l) then
      (sigmaWeightedPair
        (fun i q => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => rowCouplingFolded c K S R a n' p i q) j l)
        (fun i q => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => rowCouplingFolded c K S R a n' p i q) j l)
        (S.symWeight n' j l) (S.antiWeight n' j l)).re
    else 0)
  + ∑ n' ∈ S.resolved, ∑ j ∈ Finset.range (S.degNear + 1), ∑ l ∈ Finset.range (S.degNear + 1),
    if sel j l ∧ S.degHigh ≤ max j l then
      vecSq (fun i => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => rowCouplingVelocity c K R a n' p i) j l)
        / S.velWeight n' j l
    else 0

end CellScalars

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

def classField (m : ℕ) (modes : Finset ℤ) (F : Space → (Space →L[ℝ] Space)) (p : ℝ × ℝ) (θ : ℝ) : Fin 3 → Fin 3 → ℂ :=
  fun a b => ∑ β ∈ modes, modeMat m β F p.1 p.2 a b * Complex.exp ((azimuth m β * θ : ℝ) * Complex.I)

def classVec (m : ℕ) (modes : Finset ℤ) (F : Space → Space) (p : ℝ × ℝ) (θ : ℝ) : Fin 3 → ℂ :=
  fun a => ∑ β ∈ modes, modeVec m β F p.1 p.2 a * Complex.exp ((azimuth m β * θ : ℝ) * Complex.I)

def OpBound (M : Fin 3 → Fin 3 → ℂ) (δ : ℝ) : Prop := ∀ u : Fin 3 → ℂ, vecSq (matVec M u) ≤ δ ^ 2 * vecSq u

end CellAnalysis

end CellCert

end Breakdown

end
end

section

open Matrix

noncomputable section

namespace Breakdown.CellCert.CellFormula

structure ParamData (D : Type) [Fintype D] [DecidableEq D] where
  relCount : ℕ
  relation : Matrix (Fin relCount) D ℂ
  solved : Fin relCount → D
  skeleton : Finset D

namespace ParamData

variable {D : Type} [Fintype D] [DecidableEq D] (P : ParamData D)

def solvedSet : Finset D := Finset.univ.image P.solved

def freeSet : Finset D := Finset.univ.filter (fun d => d ∉ P.solvedSet)

def interiorSet : Finset D := P.freeSet.filter (fun d => d ∉ P.skeleton)

def solvedBlock : Matrix (Fin P.relCount) (Fin P.relCount) ℂ := fun i j => P.relation i (P.solved j)

def freePart (u : D → ℂ) : D → ℂ := fun d => if d ∈ P.solvedSet then 0 else u d

def param (w : D → ℂ) : D → ℂ :=
  P.freePart w - ∑ j : Fin P.relCount, Pi.single (P.solved j)
    ((P.solvedBlock⁻¹ *ᵥ (P.relation *ᵥ P.freePart w)) j)

end ParamData

structure IsParamData {D : Type} [Fintype D] [DecidableEq D] (P : ParamData D) : Prop where
  solved_injective : Function.Injective P.solved
  solved_not_skeleton : ∀ j, P.solved j ∉ P.skeleton
  solvedBlock_invertible : IsUnit P.solvedBlock.det

def quadFormValue {D : Type} [Fintype D] (Φ : Matrix D D ℂ) (u : D → ℂ) : ℝ :=
  (star u ⬝ᵥ (Φ *ᵥ u)).re

end Breakdown.CellCert.CellFormula

end
end

section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellFormula

open SteadyCert Assembly CellAnalysis

def edgeSign (c o : ℝ) : ℂ := if o < c then 1 else -1

def radialStripMoment (c o lo hi : ℝ) (F dF : ℝ × ℝ → ℂ) (t : ℝ → ℝ) : ℂ :=
  edgeSign c o * ∫ p in Set.Icc (min c o) (max c o) ×ˢ Set.Icc lo hi,
    ((((1 / (c - o) : ℝ)) : ℂ) * F p + (((p.1 - o) / (c - o) : ℝ) : ℂ) * dF p) * ((t p.2 : ℝ) : ℂ)

def heightStripMoment (c o lo hi : ℝ) (wt : ℝ → ℝ) (F dF : ℝ × ℝ → ℂ) (t : ℝ → ℝ) : ℂ :=
  edgeSign c o * ∫ p in Set.Icc lo hi ×ˢ Set.Icc (min c o) (max c o),
    ((((1 / (c - o) : ℝ)) : ℂ) * F p + (((p.2 - o) / (c - o) : ℝ) : ℂ) * dF p) * ((wt p.1 * t p.1 : ℝ) : ℂ)

def cornerMoment (cr orr cz oz : ℝ) (F Fr Fz Frz : ℝ × ℝ → ℂ) : ℂ :=
  edgeSign cr orr * edgeSign cz oz *
    ∫ p in Set.Icc (min cr orr) (max cr orr) ×ˢ Set.Icc (min cz oz) (max cz oz),
      ((((1 / (cr - orr) : ℝ)) : ℂ) * (((1 / (cz - oz) : ℝ)) : ℂ) * F p
        + (((1 / (cr - orr) : ℝ)) : ℂ) * (((p.2 - oz) / (cz - oz) : ℝ) : ℂ) * Fz p
        + (((p.1 - orr) / (cr - orr) : ℝ) : ℂ) * (((1 / (cz - oz) : ℝ)) : ℂ) * Fr p
        + (((p.1 - orr) / (cr - orr) : ℝ) : ℂ) * (((p.2 - oz) / (cz - oz) : ℝ) : ℂ) * Frz p)

structure FaceSegment where
  radial : Bool
  level : ℝ
  other : ℝ
  lo : ℝ
  hi : ℝ
  testCoef : ℕ → ℕ → ℝ

namespace FaceSegment

variable (S : FaceSegment)

def test (d : ℕ) (s : ℝ) : ℝ := ∑ i ∈ Finset.range (d + 1), S.testCoef d i * s ^ i

def moment (weighted : Bool) (F dFr dFz : ℝ × ℝ → ℂ) (d : ℕ) : ℂ :=
  if S.radial then radialStripMoment S.level S.other S.lo S.hi F dFr (S.test d)
  else heightStripMoment S.level S.other S.lo S.hi (fun r => if weighted then r else 1) F dFz (S.test d)

end FaceSegment

structure IsFaceSegment (S : FaceSegment) : Prop where
  other_ne : S.other ≠ S.level
  lo_lt_hi : S.lo < S.hi
  test_leading : ∀ d, S.testCoef d d ≠ 0

def presMode (m : ℕ) (n : ℤ) (P : Space → ℝ) (r z : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) * (P (cylPoint r θ z) : ℂ)

open Classical in
def IsPotentialOf (Q : Space → Space) (q : Space → ℝ) : Prop :=
  AEStronglyMeasurable q volume ∧ IsLocalSquareIntegrable (fun y => q y ^ 2) ∧
    ∀ φ : Space → ℝ, IsTestScalar φ → ∀ j : Fin 3,
      ∫ y, fderiv ℝ φ y (unitVector j) * q y = -∫ y, φ y * inner ℝ (Q y) (unitVector j)

open Classical in
def potentialOf (Q : Space → Space) : Space → ℝ :=
  if h : ∃ q, IsPotentialOf Q q then h.choose else fun _ => 0

structure CellLayout where
  order : ℕ
  box : CellBox
  bases : CellBases
  modes : Finset ℤ
  degCoef : ℕ
  degSide : ℕ
  segCount : ℕ
  segment : Fin segCount → FaceSegment
  presCount : ℕ
  presSegment : Fin presCount → FaceSegment
  cornerCount : ℕ
  corner : Fin cornerCount → ℝ × ℝ
  cornerOther : Fin cornerCount → ℝ × ℝ
  segEnd : Fin segCount → Fin 2 → Option (Fin cornerCount)
  cellCorner : Fin 2 → Fin 2 → Option (Fin cornerCount)
  sideSegments : Fin 4 → Finset (Fin segCount)
  gauge : FaceSegment
  gaugeDeleted : Finset (Fin presCount × Fin degSide)

abbrev CellDatum (modes : Finset ℤ) (Q q segs psegs corners : ℕ) :=
  (modes × Fin 3 × Fin 3 × Fin (Q + 1) × Fin (Q + 1)) ⊕ (modes × Fin 3 × Fin Q × Fin Q) ⊕
    (modes × Fin segs × Fin 3 × Fin (q + 2)) ⊕ (modes × Fin segs × Fin 3 × Fin (q + 1)) ⊕
      (modes × Fin psegs × Fin q) ⊕ (modes × Fin corners × Fin 3) ⊕ Fin corners ⊕
        (modes × Fin 4 × Fin 3 × Fin (Q + 1))

namespace CellDatum

variable {modes : Finset ℤ} {Q q segs psegs corners : ℕ}

def lowStrain (n : modes) (a b : Fin 3) (j l : Fin (Q + 1)) : CellDatum modes Q q segs psegs corners :=
  Sum.inl (n, a, b, j, l)

def lowVelocity (n : modes) (a : Fin 3) (j l : Fin Q) : CellDatum modes Q q segs psegs corners :=
  Sum.inr (Sum.inl (n, a, j, l))

def sideVelocity (n : modes) (s : Fin segs) (a : Fin 3) (d : Fin (q + 2)) :
    CellDatum modes Q q segs psegs corners :=
  Sum.inr (Sum.inr (Sum.inl (n, s, a, d)))

def sideGradient (n : modes) (s : Fin segs) (a : Fin 3) (d : Fin (q + 1)) :
    CellDatum modes Q q segs psegs corners :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl (n, s, a, d))))

def sidePressure (n : modes) (s : Fin psegs) (d : Fin q) : CellDatum modes Q q segs psegs corners :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (n, s, d)))))

def cornerVelocity (n : modes) (c : Fin corners) (a : Fin 3) : CellDatum modes Q q segs psegs corners :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (n, c, a))))))

def cornerStream (c : Fin corners) : CellDatum modes Q q segs psegs corners :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl c))))))

def extraVelocity (n : modes) (e : Fin 4) (a : Fin 3) (d : Fin (Q + 1)) :
    CellDatum modes Q q segs psegs corners :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (n, e, a, d)))))))

end CellDatum

namespace CellLayout

variable (L : CellLayout)

abbrev Datum := CellDatum L.modes L.degCoef L.degSide L.segCount L.presCount L.cornerCount

instance instDecEqDatum : DecidableEq L.Datum := Classical.decEq _

instance instFintypeDatum : Fintype L.Datum := by
  unfold Datum CellDatum; infer_instance

def velMode {k : ℕ} (n : ℤ) (x : FieldTuple k) (a : Fin 3) : ℝ × ℝ → ℂ :=
  fun p => modeVec L.order n x.1 p.1 p.2 a

def gradModeOf {k : ℕ} (n : ℤ) (x : FieldTuple k) (a b : Fin 3) : ℝ × ℝ → ℂ :=
  gradMode L.order n x.2.1 a b

def secondModeOf {k : ℕ} (n : ℤ) (x : FieldTuple k) (a b c : Fin 3) : ℝ × ℝ → ℂ :=
  modeThird L.order n x.2.2.1 a b c

def pressureGradMode {k : ℕ} (n : ℤ) (x : FieldTuple k) (a : Fin 3) : ℝ × ℝ → ℂ :=
  fun p => modeVec L.order n x.2.2.2.2 p.1 p.2 a

def gaugeValue {k : ℕ} (x : FieldTuple k) : ℂ :=
  L.gauge.moment true (fun p => presMode L.order 0 (potentialOf x.2.2.2.2) p.1 p.2)
    (L.pressureGradMode 0 x 0) (L.pressureGradMode 0 x 2) 0

def gaugeUnit : ℂ := L.gauge.moment true (fun _ => 1) (fun _ => 0) (fun _ => 0) 0

def pressureOf {k : ℕ} (x : FieldTuple k) : Space → ℝ :=
  fun y => potentialOf x.2.2.2.2 y - (L.gaugeValue x / L.gaugeUnit).re

def pressMode {k : ℕ} (n : ℤ) (x : FieldTuple k) : ℝ × ℝ → ℂ :=
  fun p => presMode L.order n (L.pressureOf x) p.1 p.2

def sideTest (e : Fin 4) (d : ℕ) : ℝ → ℝ :=
  if e.val < 2 then L.bases.heightPoly d
  else fun r => (if L.box.r₁ = 0 then r else 1) * L.bases.radialPoly d r

def extraValue {k : ℕ} (n : ℤ) (x : FieldTuple k) (e : Fin 4) (a : Fin 3) (d : ℕ) : ℂ :=
  if e.val = 0 then radialStripMoment L.box.r₁ L.box.r₂ L.box.z₁ L.box.z₂ (L.velMode n x a) (L.gradModeOf n x a 0) (L.sideTest e d)
  else if e.val = 1 then radialStripMoment L.box.r₂ L.box.r₁ L.box.z₁ L.box.z₂ (L.velMode n x a) (L.gradModeOf n x a 0) (L.sideTest e d)
  else if e.val = 2 then heightStripMoment L.box.z₁ L.box.z₂ L.box.r₁ L.box.r₂ (fun _ => 1) (L.velMode n x a) (L.gradModeOf n x a 2) (L.sideTest e d)
  else heightStripMoment L.box.z₂ L.box.z₁ L.box.r₁ L.box.r₂ (fun _ => 1) (L.velMode n x a) (L.gradModeOf n x a 2) (L.sideTest e d)

def trueData {k : ℕ} (x : FieldTuple k) : L.Datum → ℂ :=
  Sum.elim (fun i => L.bases.coef L.box (L.gradModeOf i.1 x i.2.1 i.2.2.1) i.2.2.2.1 i.2.2.2.2)
  (Sum.elim (fun i => L.bases.coef L.box (L.velMode i.1 x i.2.1) i.2.2.1 i.2.2.2)
  (Sum.elim (fun i => (L.segment i.2.1).moment false (L.velMode i.1 x i.2.2.1)
      (L.gradModeOf i.1 x i.2.2.1 0) (L.gradModeOf i.1 x i.2.2.1 2) i.2.2.2)
  (Sum.elim (fun i => if (L.segment i.2.1).radial then
        (L.segment i.2.1).moment true (L.gradModeOf i.1 x i.2.2.1 0)
          (L.secondModeOf i.1 x i.2.2.1 0 0) (L.secondModeOf i.1 x i.2.2.1 0 2) i.2.2.2
      else (L.segment i.2.1).moment true (L.gradModeOf i.1 x i.2.2.1 2)
          (L.secondModeOf i.1 x i.2.2.1 2 0) (L.secondModeOf i.1 x i.2.2.1 2 2) i.2.2.2)
  (Sum.elim (fun i => (L.presSegment i.2.1).moment true (L.pressMode i.1 x)
      (L.pressureGradMode i.1 x 0) (L.pressureGradMode i.1 x 2) i.2.2)
  (Sum.elim (fun i => cornerMoment (L.corner i.2.1).1 (L.cornerOther i.2.1).1 (L.corner i.2.1).2
      (L.cornerOther i.2.1).2 (L.velMode i.1 x i.2.2) (L.gradModeOf i.1 x i.2.2 0)
      (L.gradModeOf i.1 x i.2.2 2) (L.secondModeOf i.1 x i.2.2 0 2))
  (Sum.elim (fun c => heightStripMoment (L.corner c).2 (L.cornerOther c).2 0 (L.corner c).1 (fun r => r)
      (L.velMode 0 x 2) (L.gradModeOf 0 x 2 2) (fun _ => 1))
    (fun i => L.extraValue i.1 x i.2.1 i.2.2.1 i.2.2.2)))))))

end CellLayout

namespace CellLayout

variable (L : CellLayout)

abbrev RelIndex :=
  (L.modes × Fin 3 × Fin L.degCoef × Fin L.degCoef) ⊕ (L.modes × Fin 3 × Fin L.degCoef × Fin L.degCoef) ⊕
    (L.modes × Fin 3 × Fin L.degCoef × Fin L.degCoef) ⊕ (L.modes × Fin (L.degCoef + 1) × Fin (L.degCoef + 1)) ⊕
      (Fin (L.degCoef + 1) × Fin (L.degCoef + 1)) ⊕ (L.modes × Fin 3 × Fin L.degCoef × Fin (L.degCoef + 1)) ⊕
        (L.modes × Fin 3 × Fin L.degCoef × Fin (L.degCoef + 1)) ⊕ (Fin 2 × Fin (L.degCoef + 1) × Fin (L.degCoef + 1)) ⊕
          Fin L.segCount ⊕ (L.modes × Fin 4 × Fin 3 × Fin (L.degCoef + 1))

def segmentTestPair (s : Fin L.segCount) (t : ℝ → ℝ) (d : ℕ) : ℝ :=
  ∫ u in Set.Icc (L.segment s).lo (L.segment s).hi, t u * (L.segment s).test d u

def radialInt (f : ℝ → ℝ) : ℝ := ∫ r in Set.Icc L.box.r₁ L.box.r₂, f r

def heightInt (f : ℝ → ℝ) : ℝ := ∫ z in Set.Icc L.box.z₁ L.box.z₂, f z

def radialStiff (j i : ℕ) : ℝ :=
  L.radialInt (fun r => L.box.lineWeight r * (1 - L.box.refR r ^ 2) * deriv (L.bases.radialPoly j) r * L.bases.radialPoly i r)

def heightStiff (l i : ℕ) : ℝ :=
  L.heightInt (fun z => (1 - L.box.refZ z ^ 2) * deriv (L.bases.heightPoly l) z * L.bases.heightPoly i z)

def radialShift (i j : ℕ) : ℝ :=
  L.radialInt (fun r => L.box.lineWeight r * r * L.bases.radialPoly i r * L.bases.radialPoly j r)

def unitAt (d : L.Datum) : L.Datum → ℂ := Pi.single d 1

def strainAt (n : L.modes) (a b : Fin 3) (j l : ℕ) : L.Datum → ℂ :=
  if h : j < L.degCoef + 1 ∧ l < L.degCoef + 1 then
    L.unitAt (CellDatum.lowStrain n a b ⟨j, h.1⟩ ⟨l, h.2⟩) else 0

def velocityAt (n : L.modes) (a : Fin 3) (j l : ℕ) : L.Datum → ℂ :=
  if h : j < L.degCoef ∧ l < L.degCoef then L.unitAt (CellDatum.lowVelocity n a ⟨j, h.1⟩ ⟨l, h.2⟩) else 0

def turnRow (n : L.modes) (a : Fin 3) (j l : ℕ) : L.Datum → ℂ :=
  let k : ℂ := (azimuth L.order n : ℂ)
  if a = 0 then (k * Complex.I) • L.velocityAt n 0 j l - L.velocityAt n 1 j l
  else if a = 1 then (k * Complex.I) • L.velocityAt n 1 j l + L.velocityAt n 0 j l
  else (k * Complex.I) • L.velocityAt n 2 j l

def extraAt (n : L.modes) (e : Fin 4) (a : Fin 3) (d : ℕ) : L.Datum → ℂ :=
  if h : d < L.degCoef + 1 then L.unitAt (CellDatum.extraVelocity n e a ⟨d, h⟩) else 0

def streamAt (c : Option (Fin L.cornerCount)) : L.Datum → ℂ :=
  match c with
  | none => 0
  | some c => L.unitAt (CellDatum.cornerStream c)

open Classical in
def zeroMode : Option L.modes := if h : (0 : ℤ) ∈ L.modes then some ⟨0, h⟩ else none

def radialBeta (i : ℕ) (r : ℝ) : ℝ := if L.box.r₁ = 0 then r ^ (i + 2) else r ^ i

def relationRow : L.RelIndex → L.Datum → ℂ :=
  Sum.elim (fun ρ => if ρ.2.2.1.val = 0 then 0 else
      L.velocityAt ρ.1 ρ.2.1 ρ.2.2.1 ρ.2.2.2 -
        ∑ i ∈ Finset.range (L.degCoef + 1),
          (((L.radialStiff ρ.2.2.1 i / radialEigen L.box ρ.2.2.1 : ℝ)) : ℂ) • L.strainAt ρ.1 ρ.2.1 0 i ρ.2.2.2)
  (Sum.elim (fun ρ => if ρ.2.2.2.val = 0 then 0 else
      L.velocityAt ρ.1 ρ.2.1 ρ.2.2.1 ρ.2.2.2 -
        ∑ i ∈ Finset.range (L.degCoef + 1),
          (((L.heightStiff ρ.2.2.2 i / heightEigen L.box ρ.2.2.2 : ℝ)) : ℂ) • L.strainAt ρ.1 ρ.2.1 2 ρ.2.2.1 i)
  (Sum.elim (fun ρ =>
      ∑ i ∈ Finset.range (L.degCoef + 1), ((L.radialShift i ρ.2.2.1 : ℝ) : ℂ) • L.strainAt ρ.1 ρ.2.1 1 i ρ.2.2.2
        - L.turnRow ρ.1 ρ.2.1 ρ.2.2.1 ρ.2.2.2)
  (Sum.elim (fun ρ => ∑ a : Fin 3, L.strainAt ρ.1 a a ρ.2.1 ρ.2.2)
  (Sum.elim (fun ρ => match L.zeroMode with
      | none => 0
      | some n0 => L.strainAt n0 2 1 ρ.1 ρ.2)
  (Sum.elim (fun ρ => if L.box.r₁ = 0 ∧ ρ.2.2.2.val = L.degCoef then 0 else
      ((L.radialBeta ρ.2.2.2 L.box.r₂ : ℝ) : ℂ) • L.extraAt ρ.1 1 ρ.2.1 ρ.2.2.1
        - ((L.radialBeta ρ.2.2.2 L.box.r₁ : ℝ) : ℂ) • L.extraAt ρ.1 0 ρ.2.1 ρ.2.2.1
        - ∑ j ∈ Finset.range L.degCoef,
            ((L.radialInt (fun r => deriv (L.radialBeta ρ.2.2.2) r * L.bases.radialPoly j r) : ℝ) : ℂ) •
              L.velocityAt ρ.1 ρ.2.1 j ρ.2.2.1
        - ∑ j ∈ Finset.range (L.degCoef + 1),
            ((L.radialInt (fun r => L.radialBeta ρ.2.2.2 r * L.bases.radialPoly j r) : ℝ) : ℂ) •
              L.strainAt ρ.1 ρ.2.1 0 j ρ.2.2.1)
  (Sum.elim (fun ρ =>
      ((L.box.z₂ ^ (ρ.2.2.2 : ℕ) : ℝ) : ℂ) • L.extraAt ρ.1 3 ρ.2.1 ρ.2.2.1
        - ((L.box.z₁ ^ (ρ.2.2.2 : ℕ) : ℝ) : ℂ) • L.extraAt ρ.1 2 ρ.2.1 ρ.2.2.1
        - ∑ l ∈ Finset.range L.degCoef,
            ((L.heightInt (fun z => deriv (fun z => z ^ (ρ.2.2.2 : ℕ)) z * L.bases.heightPoly l z) : ℝ) : ℂ) •
              L.velocityAt ρ.1 ρ.2.1 ρ.2.2.1 l
        - ∑ l ∈ Finset.range (L.degCoef + 1),
            ((L.heightInt (fun z => z ^ (ρ.2.2.2 : ℕ) * L.bases.heightPoly l z) : ℝ) : ℂ) •
              L.strainAt ρ.1 ρ.2.1 2 ρ.2.2.1 l)
  (Sum.elim (fun ρ => match L.zeroMode with
      | none => 0
      | some n0 => if L.box.r₁ ≠ 0 then 0 else
          ((L.box.r₂ * L.box.r₂ ^ (ρ.2.2 : ℕ) : ℝ) : ℂ) • L.extraAt n0 1 (if ρ.1 = 0 then 0 else 1) ρ.2.1
            - ∑ j ∈ Finset.range (L.degCoef + 1),
                ((L.radialInt (fun r => r * deriv (fun r => r * r ^ (ρ.2.2 : ℕ)) r * L.bases.radialPoly j r) : ℝ) : ℂ) •
                  (if ρ.1 = 0 then L.strainAt n0 1 1 j ρ.2.1 else -L.strainAt n0 0 1 j ρ.2.1)
            - ∑ j ∈ Finset.range (L.degCoef + 1),
                ((L.radialInt (fun r => r * r ^ (ρ.2.2 : ℕ) * L.bases.radialPoly j r) : ℝ) : ℂ) •
                  L.strainAt n0 (if ρ.1 = 0 then 0 else 1) 0 j ρ.2.1)
  (Sum.elim (fun s => match L.zeroMode with
      | none => 0
      | some n0 =>
        if (L.segment s).radial then
          (((L.segment s).level / (L.segment s).testCoef 0 0 : ℝ) : ℂ) •
              (if h : 0 < L.degSide + 2 then L.unitAt (CellDatum.sideVelocity n0 s 0 ⟨0, h⟩) else 0)
            + L.streamAt (L.segEnd s 1) - L.streamAt (L.segEnd s 0)
        else
          ((1 / (L.segment s).testCoef 1 1 : ℝ) : ℂ) •
              (L.unitAt (CellDatum.sideVelocity n0 s 2 ⟨1, by omega⟩)
                - (((L.segment s).testCoef 1 0 / (L.segment s).testCoef 0 0 : ℝ) : ℂ) •
                    L.unitAt (CellDatum.sideVelocity n0 s 2 ⟨0, by omega⟩))
            - L.streamAt (L.segEnd s 1) + L.streamAt (L.segEnd s 0))
  (fun ρ => if ¬ (ρ.2.1.val = 0 ∧ L.box.r₁ = 0) ∧ (if ρ.2.1.val < 2 then ρ.2.2.2.val ≤ L.degSide
        else if L.box.r₁ = 0 then ρ.2.2.2.val ≤ L.degSide else ρ.2.2.2.val ≤ L.degSide + 1) then
      L.extraAt ρ.1 ρ.2.1 ρ.2.2.1 ρ.2.2.2 -
        ∑ s ∈ L.sideSegments ρ.2.1, ∑ d' : Fin (L.degSide + 2),
          ((L.segmentTestPair s (L.sideTest ρ.2.1 ρ.2.2.2) d' : ℝ) : ℂ) •
            L.unitAt (CellDatum.sideVelocity ρ.1 s ρ.2.2.1 d')
    else 0)))))))))

end CellLayout

namespace CellLayout

variable (L : CellLayout)

def IsSkeletonDatum (d : L.Datum) : Prop :=
  Sum.elim (fun _ => False) (Sum.elim (fun _ => False) (Sum.elim (fun _ => True) (Sum.elim (fun _ => True)
    (Sum.elim (fun _ => True) (Sum.elim (fun _ => True) (Sum.elim (fun _ => True) (fun _ => False))))))) d

open Classical in
def lowEntry (i : ℤ × Fin 3 × Fin 4 × ℕ × ℕ) : Option L.Datum :=
  if hn : i.1 ∈ L.modes then
    if hb : i.2.2.1.val < 3 then
      (if h : i.2.2.2.1 < L.degCoef + 1 ∧ i.2.2.2.2 < L.degCoef + 1 then
        some (CellDatum.lowStrain ⟨i.1, hn⟩ i.2.1 ⟨i.2.2.1.val, hb⟩ ⟨i.2.2.2.1, h.1⟩ ⟨i.2.2.2.2, h.2⟩) else none)
    else
      (if h : i.2.2.2.1 < L.degCoef ∧ i.2.2.2.2 < L.degCoef then
        some (CellDatum.lowVelocity ⟨i.1, hn⟩ i.2.1 ⟨i.2.2.2.1, h.1⟩ ⟨i.2.2.2.2, h.2⟩) else none)
  else none

def realCoord (w : L.Datum × Fin 2 → ℝ) : L.Datum → ℂ := fun d => (w (d, 0) : ℂ) + (w (d, 1) : ℂ) * Complex.I

def realPart (u : L.Datum → ℂ) : L.Datum × Fin 2 → ℝ := fun p => if p.2 = 0 then (u p.1).re else (u p.1).im

end CellLayout

structure IsCellLayout {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases)
    (L : CellLayout) : Prop where
  order_eq : L.order = c.order
  box_eq : L.box = K
  bases_eq : L.bases = B
  modes_eq : L.modes = S.resolved
  degCoef_eq : L.degCoef = S.degHigh
  degSide_eq : L.degSide = S.degLow
  box_valid : IsCellBox K
  bases_valid : IsCellBases K B
  segment_valid : ∀ s, IsFaceSegment (L.segment s)
  presSegment_valid : ∀ s, IsFaceSegment (L.presSegment s)
  gauge_valid : IsFaceSegment L.gauge ∧ L.gauge.testCoef 0 0 ≠ 0 ∧ 0 ≤ L.gauge.lo
  segment_on_side : ∀ s, ((L.segment s).radial ∧ ((L.segment s).level = K.r₁ ∨ (L.segment s).level = K.r₂) ∧
      K.z₁ ≤ (L.segment s).lo ∧ (L.segment s).hi ≤ K.z₂ ∧ (L.segment s).level ≠ 0) ∨
    (¬ (L.segment s).radial ∧ ((L.segment s).level = K.z₁ ∨ (L.segment s).level = K.z₂) ∧
      K.r₁ ≤ (L.segment s).lo ∧ (L.segment s).hi ≤ K.r₂)
  segment_other_in_box : ∀ s, ((L.segment s).radial → (L.segment s).other = K.r₁ + K.r₂ - (L.segment s).level) ∧
    (¬ (L.segment s).radial → (L.segment s).other = K.z₁ + K.z₂ - (L.segment s).level)
  corner_is_corner : ∀ c, ((L.corner c).1 = K.r₁ ∨ (L.corner c).1 = K.r₂) ∧ ((L.corner c).2 = K.z₁ ∨ (L.corner c).2 = K.z₂)
    ∧ (L.corner c).1 ≠ 0
  corner_other : ∀ c, (L.cornerOther c).1 = K.r₁ + K.r₂ - (L.corner c).1 ∧ (L.cornerOther c).2 = K.z₁ + K.z₂ - (L.corner c).2
  segEnd_spec : ∀ s e c, L.segEnd s e = some c →
    L.corner c = (if (L.segment s).radial then ((L.segment s).level, if e = 0 then (L.segment s).lo else (L.segment s).hi)
      else (if e = 0 then (L.segment s).lo else (L.segment s).hi, (L.segment s).level))
  segEnd_axis : ∀ s e, L.segEnd s e = none → ¬ (L.segment s).radial ∧ e = 0 ∧ (L.segment s).lo = 0
  radial_test_const : ∀ s, (L.segment s).radial → (L.segment s).testCoef 0 0 ≠ 0
  height_test_affine : ∀ s, ¬ (L.segment s).radial → (L.segment s).testCoef 0 0 ≠ 0 ∧ (L.segment s).testCoef 1 1 ≠ 0
  degSide_pos : 1 ≤ L.degSide
  degSide_le : L.degSide + 1 ≤ L.degCoef
  cellCorner_spec : ∀ i j c, L.cellCorner i j = some c →
    L.corner c = (if i = 0 then K.r₁ else K.r₂, if j = 0 then K.z₁ else K.z₂)
  cellCorner_axis : ∀ i j, L.cellCorner i j = none → i = 0 ∧ K.r₁ = 0
  sideSegments_spec : ∀ e s, s ∈ L.sideSegments e →
    ((L.segment s).radial ↔ e.val < 2) ∧
      (L.segment s).level = (if e.val = 0 then K.r₁ else if e.val = 1 then K.r₂ else if e.val = 2 then K.z₁ else K.z₂)
  sideSegments_cover : ∀ e, (e.val = 0 → K.r₁ ≠ 0) → ∀ u, (if e.val < 2 then K.z₁ ≤ u ∧ u ≤ K.z₂ else K.r₁ ≤ u ∧ u ≤ K.r₂) →
    ∃ s ∈ L.sideSegments e, (L.segment s).lo ≤ u ∧ u ≤ (L.segment s).hi
  sideSegments_disjoint : ∀ e, ∀ s ∈ L.sideSegments e, ∀ s' ∈ L.sideSegments e, s ≠ s' →
    (L.segment s).hi ≤ (L.segment s').lo ∨ (L.segment s').hi ≤ (L.segment s).lo
  segments_on_sides : ∀ s, ∃ e, s ∈ L.sideSegments e
  segment_orthonormal : ∀ s d d', d ≤ L.degSide + 1 → d' ≤ L.degSide + 1 →
    ∫ u in Set.Icc (L.segment s).lo (L.segment s).hi, (L.segment s).test d u * (L.segment s).test d' u =
      if d = d' then 1 else 0

structure IsCellParam (L : CellLayout) (P : ParamData L.Datum) (sel : Fin P.relCount → L.RelIndex) : Prop where
  param : IsParamData P
  rows : ∀ i, P.relation i = L.relationRow (sel i)
  skeleton_spec : ∀ d ∈ P.skeleton, L.IsSkeletonDatum d

namespace CellLayout

variable (L : CellLayout)

def cornerAt (n : L.modes) (i j : Fin 2) (a : Fin 3) : L.Datum → ℂ :=
  match L.cellCorner i j with
  | none => 0
  | some c => L.unitAt (CellDatum.cornerVelocity n c a)

def sideGradientRow (n : L.modes) (e : Fin 4) (a : Fin 3) (t : ℝ → ℝ) : L.Datum → ℂ :=
  ∑ s ∈ L.sideSegments e, ∑ d : Fin (L.degSide + 1),
    ((L.segmentTestPair s t d : ℝ) : ℂ) • L.unitAt (CellDatum.sideGradient n s a d)

def sideRadius (e : Fin 4) : ℝ := if e.val = 0 then L.box.r₁ else L.box.r₂

def sideHeightIndex (e : Fin 4) : Fin 2 := if e.val = 2 then 0 else 1

def sideRadialIndex (e : Fin 4) : Fin 2 := if e.val = 0 then 0 else 1

def sideVelocityRow (n : L.modes) (e : Fin 4) (a : Fin 3) (f : ℝ → ℝ) : L.Datum → ℂ :=
  ∑ s ∈ L.sideSegments e, ∑ d : Fin (L.degSide + 2),
    ((L.segmentTestPair s f d : ℝ) : ℂ) • L.unitAt (CellDatum.sideVelocity n s a d)

def turnSideRow (n : L.modes) (e : Fin 4) (a : Fin 3) (f : ℝ → ℝ) : L.Datum → ℂ :=
  let k : ℂ := (azimuth L.order n : ℂ)
  if a = 0 then (k * Complex.I) • L.sideVelocityRow n e 0 f - L.sideVelocityRow n e 1 f
  else if a = 1 then (k * Complex.I) • L.sideVelocityRow n e 1 f + L.sideVelocityRow n e 0 f
  else (k * Complex.I) • L.sideVelocityRow n e 2 f

def faceBaseRow (n : L.modes) (e : Fin 4) (a b : Fin 3) (l : ℕ) : L.Datum → ℂ :=
  if e.val < 2 then
    (if b = 2 then
      ((L.bases.heightPoly l L.box.z₂ : ℝ) : ℂ) • L.cornerAt n (sideRadialIndex e) 1 a
        - ((L.bases.heightPoly l L.box.z₁ : ℝ) : ℂ) • L.cornerAt n (sideRadialIndex e) 0 a
        - L.sideVelocityRow n e a (deriv (L.bases.heightPoly l))
    else if b = 1 then
      ((1 / L.sideRadius e : ℝ) : ℂ) • L.turnSideRow n e a (L.bases.heightPoly l)
    else L.sideGradientRow n e a (L.bases.heightPoly l))
  else
    (if b = 0 then
      ((L.box.r₂ * L.bases.radialPoly l L.box.r₂ : ℝ) : ℂ) • L.cornerAt n 1 (sideHeightIndex e) a
        - ((L.box.r₁ * L.bases.radialPoly l L.box.r₁ : ℝ) : ℂ) • L.cornerAt n 0 (sideHeightIndex e) a
        - L.sideVelocityRow n e a (deriv (fun r => r * L.bases.radialPoly l r))
    else if b = 1 then
      L.turnSideRow n e a (L.bases.radialPoly l)
    else L.sideGradientRow n e a (L.bases.radialPoly l))

def strainFaceRow (n : L.modes) (e : Fin 4) (a b : Fin 3) (l : ℕ) : L.Datum → ℂ :=
  if e.val < 2 ∧ a = 0 ∧ b = 0 then -(L.faceBaseRow n e 1 1 l + L.faceBaseRow n e 2 2 l)
  else if 2 ≤ e.val ∧ a = 2 ∧ b = 2 then -(L.faceBaseRow n e 0 0 l + L.faceBaseRow n e 1 1 l)
  else L.faceBaseRow n e a b l

end CellLayout

namespace CellLayout

variable (L : CellLayout)

def negMode (n : L.modes) : L.modes := if h : -n.1 ∈ L.modes then ⟨-n.1, h⟩ else n

def conjDatum : L.Datum → L.Datum :=
  Sum.map (fun i => (L.negMode i.1, i.2)) (Sum.map (fun i => (L.negMode i.1, i.2))
    (Sum.map (fun i => (L.negMode i.1, i.2)) (Sum.map (fun i => (L.negMode i.1, i.2))
      (Sum.map (fun i => (L.negMode i.1, i.2)) (Sum.map (fun i => (L.negMode i.1, i.2))
        (Sum.map id (fun i => (L.negMode i.1, i.2))))))))

def modeOf : L.Datum → ℤ :=
  Sum.elim (fun i => i.1.1) (Sum.elim (fun i => i.1.1) (Sum.elim (fun i => i.1.1) (Sum.elim (fun i => i.1.1)
    (Sum.elim (fun i => i.1.1) (Sum.elim (fun i => i.1.1) (Sum.elim (fun _ => 0) (fun i => i.1.1)))))))

def IsPlaneDeleted (d : L.Datum) : Prop :=
  Sum.elim (fun _ => False) (Sum.elim (fun _ => False)
    (Sum.elim (fun i => ¬ (L.segment i.2.1).radial ∧ (L.segment i.2.1).level = 0 ∧ i.2.2.1 = 2)
    (Sum.elim (fun i => ¬ (L.segment i.2.1).radial ∧ (L.segment i.2.1).level = 0 ∧ i.2.2.1 ≠ 2)
    (Sum.elim (fun _ => False)
    (Sum.elim (fun i => (L.corner i.2.1).2 = 0 ∧ i.2.2 = 2)
    (Sum.elim (fun c => (L.corner c).2 = 0) (fun _ => False))))))) d

def IsGaugeDeleted (d : L.Datum) : Prop :=
  Sum.elim (fun _ => False) (Sum.elim (fun _ => False) (Sum.elim (fun _ => False) (Sum.elim (fun _ => False)
    (Sum.elim (fun i => (i.1 : ℤ) = 0 ∧ (i.2.1, i.2.2) ∈ L.gaugeDeleted) (fun _ => False))))) d

def IsSystemCoord (p : L.Datum × Fin 2) : Prop :=
  (0 < L.modeOf p.1 ∨ (L.modeOf p.1 = 0 ∧ p.2 = 0)) ∧ ¬ L.IsPlaneDeleted p.1 ∧ ¬ L.IsGaugeDeleted p.1

def partSign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

open Classical in
def expandSystem (ρ : L.Datum × Fin 2 → ℝ) : L.Datum × Fin 2 → ℝ := fun p =>
  if L.IsSystemCoord p then ρ p
  else if L.modeOf p.1 < 0 ∧ L.IsSystemCoord (L.conjDatum p.1, p.2) then partSign p.2 * ρ (L.conjDatum p.1, p.2)
  else 0

end CellLayout

structure IsPressureLayout {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases)
    (L : CellLayout) : Prop where
  layout : IsCellLayout c K S B L
  modes_symm : ∀ n ∈ L.modes, -n ∈ L.modes
  presSegment_on_side : ∀ s, ((L.presSegment s).radial ∧ ((L.presSegment s).level = K.r₁ ∨ (L.presSegment s).level = K.r₂) ∧
      K.z₁ ≤ (L.presSegment s).lo ∧ (L.presSegment s).hi ≤ K.z₂ ∧ (L.presSegment s).level ≠ 0) ∨
    (¬ (L.presSegment s).radial ∧ ((L.presSegment s).level = K.z₁ ∨ (L.presSegment s).level = K.z₂) ∧
      K.r₁ ≤ (L.presSegment s).lo ∧ (L.presSegment s).hi ≤ K.r₂)
  presSegment_other_in_box : ∀ s, ((L.presSegment s).radial → (L.presSegment s).other = K.r₁ + K.r₂ - (L.presSegment s).level) ∧
    (¬ (L.presSegment s).radial → (L.presSegment s).other = K.z₁ + K.z₂ - (L.presSegment s).level)
  presSides_cover : ∀ (e : Fin 4), (e.val = 0 → K.r₁ ≠ 0) → ∀ u,
    (if e.val < 2 then K.z₁ ≤ u ∧ u ≤ K.z₂ else K.r₁ ≤ u ∧ u ≤ K.r₂) →
    ∃ s, ((L.presSegment s).radial ↔ e.val < 2) ∧
      (L.presSegment s).level = (if e.val = 0 then K.r₁ else if e.val = 1 then K.r₂ else if e.val = 2 then K.z₁ else K.z₂) ∧
      (L.presSegment s).lo ≤ u ∧ u ≤ (L.presSegment s).hi
  presSides_disjoint : ∀ s s', s ≠ s' → (L.presSegment s).radial = (L.presSegment s').radial →
    (L.presSegment s).level = (L.presSegment s').level →
    (L.presSegment s).hi ≤ (L.presSegment s').lo ∨ (L.presSegment s').hi ≤ (L.presSegment s).lo
  presSegment_orthonormal : ∀ s d d', d < L.degSide → d' < L.degSide →
    ∫ u in Set.Icc (L.presSegment s).lo (L.presSegment s).hi,
      (L.presSegment s).test d u * (L.presSegment s).test d' u = if d = d' then 1 else 0

structure GaugeShift (k : ℕ) where
  left : FieldTuple k → ℝ
  right : FieldTuple k → ℝ
  point : FieldTuple k → ℝ → ℝ

def radialWeightIntegral (t : ℝ → ℝ) (r : ℝ) : ℝ := ∫ ρ in (0 : ℝ)..r, ρ * t ρ

namespace CellLayout

variable (L : CellLayout)

def pressureShift {k : ℕ} (g : GaugeShift k) (x : FieldTuple k) : L.Datum → ℂ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0)
    (Sum.elim (fun i => if (i.1 : ℤ) = 0 then
        (if (L.presSegment i.2.1).radial then
          (((if (L.presSegment i.2.1).level = L.box.r₁ then g.left x else g.right x) *
              ∫ z in (L.presSegment i.2.1).lo..(L.presSegment i.2.1).hi, (L.presSegment i.2.1).test i.2.2 z : ℝ) : ℂ)
        else ((g.point x (L.presSegment i.2.1).hi *
                radialWeightIntegral ((L.presSegment i.2.1).test i.2.2) (L.presSegment i.2.1).hi
              - g.point x (L.presSegment i.2.1).lo *
                radialWeightIntegral ((L.presSegment i.2.1).test i.2.2) (L.presSegment i.2.1).lo : ℝ) : ℂ))
      else 0)
    (fun _ => 0)))))

def shiftedData {k : ℕ} (g : GaugeShift k) (x : FieldTuple k) : L.Datum → ℂ :=
  fun d => L.trueData x d + L.pressureShift g x d

end CellLayout

structure GaugeSpec (L : CellLayout) where
  edge : Option (Fin L.presCount × Fin L.degSide)
  roots : Finset (Fin L.presCount × Fin L.degSide)

namespace CellLayout

variable (L : CellLayout)

def shiftCoefLeft (i : Fin L.presCount × Fin L.degSide) : ℝ :=
  if (L.presSegment i.1).radial then
    (if (L.presSegment i.1).level = L.box.r₁ then
      ∫ z in (L.presSegment i.1).lo..(L.presSegment i.1).hi, (L.presSegment i.1).test i.2 z else 0)
  else
    (if (L.presSegment i.1).hi = L.box.r₂ then 0 else
        radialWeightIntegral ((L.presSegment i.1).test i.2) (L.presSegment i.1).hi)
      - (if (L.presSegment i.1).lo = L.box.r₂ then 0 else
        radialWeightIntegral ((L.presSegment i.1).test i.2) (L.presSegment i.1).lo)

def shiftCoefRight (i : Fin L.presCount × Fin L.degSide) : ℝ :=
  if (L.presSegment i.1).radial then
    (if (L.presSegment i.1).level = L.box.r₁ then 0 else
      ∫ z in (L.presSegment i.1).lo..(L.presSegment i.1).hi, (L.presSegment i.1).test i.2 z)
  else
    (if (L.presSegment i.1).hi = L.box.r₂ then
        radialWeightIntegral ((L.presSegment i.1).test i.2) (L.presSegment i.1).hi else 0)
      - (if (L.presSegment i.1).lo = L.box.r₂ then
        radialWeightIntegral ((L.presSegment i.1).test i.2) (L.presSegment i.1).lo else 0)

def pressureDatumValue {k : ℕ} (x : FieldTuple k) (i : Fin L.presCount × Fin L.degSide) : ℝ :=
  match L.zeroMode with
  | none => 0
  | some n0 => (L.trueData x (CellDatum.sidePressure n0 i.1 i.2)).re

def gaugeJump {k : ℕ} (sp : GaugeSpec L) (x : FieldTuple k) : ℝ :=
  match sp.edge with
  | none => 0
  | some e => -(L.pressureDatumValue x e) / L.shiftCoefRight e

def gaugeShiftOf {k : ℕ} (left right : FieldTuple k → ℝ) : GaugeShift k where
  left := left
  right := right
  point := fun x r => if r = L.box.r₂ then right x else left x

end CellLayout

structure IsGaugeSpec (L : CellLayout) (sp : GaugeSpec L) : Prop where
  deleted_eq : ∀ i, i ∈ L.gaugeDeleted ↔ (sp.edge = some i ∨ i ∈ sp.roots)
  edge_not_root : ∀ e, sp.edge = some e → e ∉ sp.roots
  zero_mode : (0 : ℤ) ∈ L.modes
  box_ne : L.box.r₁ ≠ L.box.r₂
  edge_right_ne : ∀ e, sp.edge = some e → L.shiftCoefRight e ≠ 0
  edge_balanced : ∀ e, sp.edge = some e → L.shiftCoefLeft e + L.shiftCoefRight e = 0
  whole_sides : ∀ s, ((L.presSegment s).radial → (L.presSegment s).lo = L.box.z₁ ∧ (L.presSegment s).hi = L.box.z₂) ∧
    (¬ (L.presSegment s).radial → (L.presSegment s).lo = L.box.r₁ ∧ (L.presSegment s).hi = L.box.r₂)

end CellFormula

end CellCert

end Breakdown

end
end

section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellEnergy

open CellAnalysis CellFormula

section Rows

variable {D : Type} [Fintype D] [DecidableEq D]

def formOfRows {ι : Type} [Fintype ι] (rows : ι → D → ℂ) (G : Matrix ι ι ℂ) : Matrix D D ℂ :=
  fun d d' => ∑ i, ∑ i', (starRingEnd ℂ) (rows i d) * G i i' * rows i' d'

def testSupForm {ι : Type} [Fintype ι] [DecidableEq ι] (rows : ι → D → ℂ) (G : Matrix ι ι ℂ) : Matrix D D ℂ :=
  formOfRows rows G⁻¹

end Rows

structure LowIndex (D : Type) (modes : Finset ℤ) (Q q : ℕ) where
  strainSlot : modes → Fin 3 → Fin 3 → Fin (Q + 1) → Fin (Q + 1) → D
  velocitySlot : modes → Fin 3 → Fin Q → Fin Q → D
  radialFaceRow : modes → Fin 2 → Fin 3 → Fin 3 → Fin (q + 1) → D → ℂ
  heightFaceRow : modes → Fin 2 → Fin 3 → Fin 3 → Fin (q + 1) → D → ℂ

def basisFn (B : CellBases) (j l : ℕ) (p : ℝ × ℝ) : ℝ := B.radialPoly j p.1 * B.heightPoly l p.2

def monomial (j l : ℕ) (p : ℝ × ℝ) : ℝ := p.1 ^ j * p.2 ^ l

def radialSlope (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun r : ℝ => f (r, p.2)) p.1

def heightSlope (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun z : ℝ => f (p.1, z)) p.2

def rectIntegral (K : CellBox) (f : ℝ × ℝ → ℝ) : ℝ := ∫ p in K.rect, f p

def testInnerMatrix (K : CellBox) {ι : Type} (m : ℝ × ℝ → ℝ) (P : ι → ℝ × ℝ → ℝ) : Matrix ι ι ℂ :=
  fun i i' => ((rectIntegral K (fun p => m p * P i p * P i' p) : ℝ) : ℂ)

def frameTurn (c b : Fin 3) : ℝ :=
  if c = 1 ∧ b = 0 then 1 else if c = 0 ∧ b = 1 then -1 else 0

def angularComb (k : ℝ) (a b : Fin 3) : Fin 3 → Fin 3 → ℂ := fun a' b' =>
  (if a' = a ∧ b' = b then Complex.I * (k : ℂ) else 0)
    - (if a' = a then (frameTurn b' b : ℂ) else 0) - (if b' = b then (frameTurn a' a : ℂ) else 0)

def angularArray (k : ℝ) (C : Fin 3 → Fin 3 → ℂ) : Fin 3 → Fin 3 → ℂ :=
  fun a' b' => ∑ a : Fin 3, ∑ b : Fin 3, C a b * angularComb k a b a' b'

def unitArray (a b : Fin 3) : Fin 3 → Fin 3 → ℂ := fun a' b' => if a' = a ∧ b' = b then 1 else 0

def curlArray (i : Fin 3) : Fin 3 → Fin 3 → ℂ := fun a b => (CellCert.permSign i b a : ℂ)

section Cell

variable {D : Type} [Fintype D] [DecidableEq D] {modes : Finset ℤ} {Q q : ℕ}
  (K : CellBox) (B : CellBases) (I : LowIndex D modes Q q)

def lowRow (n : modes) (C : Fin 3 → Fin 3 → ℂ) (j l : Fin (Q + 1)) : D → ℂ :=
  fun d => ∑ a : Fin 3, ∑ b : Fin 3, C a b * (if d = I.strainSlot n a b j l then 1 else 0)

def radialFaceComp (n : modes) (C : Fin 3 → Fin 3 → ℂ) (e : Fin 2) (l : Fin (q + 1)) : D → ℂ :=
  fun d => ∑ a : Fin 3, ∑ b : Fin 3, C a b * I.radialFaceRow n e a b l d

def heightFaceComp (n : modes) (C : Fin 3 → Fin 3 → ℂ) (e : Fin 2) (j : Fin (q + 1)) : D → ℂ :=
  fun d => ∑ a : Fin 3, ∑ b : Fin 3, C a b * I.heightFaceRow n e a b j d

def lowPairRow (n : modes) (C : Fin 3 → Fin 3 → ℂ) (φ : ℝ × ℝ → ℝ) : D → ℂ :=
  fun d => ∑ j : Fin (Q + 1), ∑ l : Fin (Q + 1),
    ((rectIntegral K (fun p => basisFn B j l p * φ p) : ℝ) : ℂ) * lowRow I n C j l d

def heightMoment (l l' : ℕ) : ℝ := ∫ z in Set.Icc K.z₁ K.z₂, z ^ l * B.heightPoly l' z

def radialMoment (j j' : ℕ) : ℝ := ∫ r in Set.Icc K.r₁ K.r₂, K.lineWeight r * r ^ j * B.radialPoly j' r

def radialProjForm (n : modes) (C : Fin 3 → Fin 3 → ℂ) : Matrix D D ℂ :=
  formOfRows (fun jl : Fin (Q + 1) × Fin (Q + 1) => lowRow I n C jl.1 jl.2)
    (fun jl jl' => ((K.innerRadius * rectIntegral K (fun p => K.lineWeight p.1 * (1 - K.refR p.1 ^ 2)
      * radialSlope (basisFn B jl.1 jl.2) p * radialSlope (basisFn B jl'.1 jl'.2) p) : ℝ) : ℂ))

def heightProjForm (n : modes) (C : Fin 3 → Fin 3 → ℂ) : Matrix D D ℂ :=
  formOfRows (fun jl : Fin (Q + 1) × Fin (Q + 1) => lowRow I n C jl.1 jl.2)
    (fun jl jl' => ((K.innerRadius * rectIntegral K (fun p => K.lineWeight p.1 * (1 - K.refZ p.2 ^ 2)
      * heightSlope (basisFn B jl.1 jl.2) p * heightSlope (basisFn B jl'.1 jl'.2) p) : ℝ) : ℂ))

def radialInnerWeight (p : ℝ × ℝ) : ℝ := (p.1 - K.r₁) * (1 - K.refR p.1 ^ 2)

def heightInnerWeight (p : ℝ × ℝ) : ℝ := (p.1 - K.r₁) * (1 - K.refZ p.2 ^ 2)

def radialInnerForm (n : modes) (C : Fin 3 → Fin 3 → ℂ) : Matrix D D ℂ :=
  testSupForm (fun jl : Fin (Q - 1) × Fin (Q + 1) =>
      lowPairRow K B I n C (fun p => -radialSlope (fun p' => radialInnerWeight K p' * monomial jl.1 jl.2 p') p))
    (testInnerMatrix K (radialInnerWeight K) (fun jl : Fin (Q - 1) × Fin (Q + 1) => monomial jl.1 jl.2))

def heightInnerForm (n : modes) (C : Fin 3 → Fin 3 → ℂ) : Matrix D D ℂ :=
  testSupForm (fun jl : Fin Q × Fin Q =>
      lowPairRow K B I n C (fun p => -heightSlope (fun p' => heightInnerWeight K p' * monomial jl.1 jl.2 p') p))
    (testInnerMatrix K (heightInnerWeight K) (fun jl : Fin Q × Fin Q => monomial jl.1 jl.2))

def radialOuterTest (j l : ℕ) (p : ℝ × ℝ) : ℝ := K.lineWeight p.1 * monomial j l p

def radialOuterRow (n : modes) (C : Fin 3 → Fin 3 → ℂ) (j : Fin Q) (l : Fin (q + 1)) : D → ℂ :=
  fun d => (∑ l' : Fin (q + 1), ((heightMoment K B l l' : ℝ) : ℂ) *
      (((K.r₂ * K.lineWeight K.r₂ * K.r₂ ^ (j : ℕ) : ℝ) : ℂ) * radialFaceComp I n C 1 l' d
        + ((K.r₁ * K.lineWeight K.r₁ * K.r₁ ^ (j : ℕ) : ℝ) : ℂ) * radialFaceComp I n C 0 l' d))
    + lowPairRow K B I n C (fun p => -radialSlope (fun p' => p'.1 * K.refR p'.1 * radialOuterTest K j l p') p) d

def radialOuterForm (n : modes) (C : Fin 3 → Fin 3 → ℂ) : Matrix D D ℂ :=
  testSupForm (fun jl : Fin Q × Fin (q + 1) => radialOuterRow K B I n C jl.1 jl.2)
    (testInnerMatrix K (fun p => p.1) (fun jl : Fin Q × Fin (q + 1) => radialOuterTest K jl.1 jl.2))

def heightOuterRow (n : modes) (C : Fin 3 → Fin 3 → ℂ) (j : Fin (q + 1)) (l : Fin (Q + 1)) : D → ℂ :=
  fun d => (∑ j' : Fin (q + 1), ((radialMoment K B j j' : ℝ) : ℂ) *
      (((K.z₂ ^ (l : ℕ) : ℝ) : ℂ) * heightFaceComp I n C 1 j' d
        + ((K.z₁ ^ (l : ℕ) : ℝ) : ℂ) * heightFaceComp I n C 0 j' d))
    + lowPairRow K B I n C (fun p => -heightSlope (fun p' => p'.1 * K.refZ p'.2 * monomial j l p') p) d

def heightOuterForm (n : modes) (C : Fin 3 → Fin 3 → ℂ) : Matrix D D ℂ :=
  testSupForm (fun jl : Fin (q + 1) × Fin (Q + 1) => heightOuterRow K B I n C jl.1 jl.2)
    (testInnerMatrix K (fun p => p.1) (fun jl : Fin (q + 1) × Fin (Q + 1) => monomial jl.1 jl.2))

def angularTest (j l : ℕ) (p : ℝ × ℝ) : ℝ := p.1 * monomial j l p

def angularAxisForm (n : modes) (C : Fin 3 → Fin 3 → ℂ) : Matrix D D ℂ :=
  testSupForm (fun jl : Fin (Q + 1) × Fin (Q + 1) => lowPairRow K B I n C (fun p => angularTest jl.1 jl.2 p))
    (testInnerMatrix K (fun p => p.1) (fun jl : Fin (Q + 1) × Fin (Q + 1) => angularTest jl.1 jl.2))

def angularOffWeight (p : ℝ × ℝ) : ℝ := (K.r₂ - p.1) / (p.1 * K.r₂)

def angularOffForm (n : modes) (C : Fin 3 → Fin 3 → ℂ) : Matrix D D ℂ :=
  formOfRows (fun jl : Fin (Q + 1) × Fin (Q + 1) => lowRow I n C jl.1 jl.2)
      (fun jl jl' => if jl = jl' then ((K.r₂⁻¹ : ℝ) : ℂ) else 0)
    + testSupForm (fun jl : Fin Q × Fin (Q + 1) =>
        lowPairRow K B I n C (fun p => angularOffWeight K p * angularTest jl.1 jl.2 p))
      (testInnerMatrix K (angularOffWeight K) (fun jl : Fin Q × Fin (Q + 1) => angularTest jl.1 jl.2))

open Classical in
def componentForm (m : ℕ) (n : modes) (C : Fin 3 → Fin 3 → ℂ) : Matrix D D ℂ :=
  radialProjForm K B I n C + (if K.r₁ = 0 then 0 else radialInnerForm K B I n C) + radialOuterForm K B I n C
    + heightProjForm K B I n C + (if K.r₁ = 0 then 0 else heightInnerForm K B I n C) + heightOuterForm K B I n C
    + (if K.r₁ = 0 then angularAxisForm K B I n (angularArray (azimuth m n) C)
        else angularOffForm K B I n (angularArray (azimuth m n) C))

def topForm (n : modes) : Matrix D D ℂ :=
  ∑ a : Fin 3,
    (formOfRows (fun jl : Fin (Q + 1) × Fin (Q + 1) => lowRow I n (unitArray a 0) jl.1 jl.2)
        (fun jl jl' => if jl = jl' ∧ Q - 1 ≤ (jl.1 : ℕ) then 1 else 0)
      + formOfRows (fun jl : Fin (Q + 1) × Fin (Q + 1) => lowRow I n (unitArray a 2) jl.1 jl.2)
        (fun jl jl' => if jl = jl' ∧ (jl.1 : ℕ) ≤ Q - 1 ∧ Q - 1 ≤ (jl.2 : ℕ) then 1 else 0))

def energyForm (m : ℕ) (energyWeight vorticityWeight tailShift : ℤ → ℝ) : Matrix D D ℂ :=
  ∑ n : modes,
    (((energyWeight n : ℝ) : ℂ) • ∑ a : Fin 3, ∑ b : Fin 3, componentForm K B I m n (unitArray a b)
      + ((vorticityWeight n : ℝ) : ℂ) • ∑ i : Fin 3, componentForm K B I m n (curlArray i)
      - ((tailShift n : ℝ) : ℂ) • topForm I n)

end Cell

inductive LowSlot (Q : ℕ) where
  | strain (a b : Fin 3) (j l : Fin (Q + 1))
  | velocity (a : Fin 3) (j l : Fin Q)
  deriving DecidableEq, Fintype

def slotValue (B : CellBases) {Q : ℕ} : LowSlot Q → ℝ × ℝ → (Fin 3 → Fin 3 → ℂ) × (Fin 3 → ℂ)
  | .strain a b j l, p => (fun a' b' => if a' = a ∧ b' = b then ((basisFn B j l p : ℝ) : ℂ) else 0, fun _ => 0)
  | .velocity a j l, p => (fun _ _ => 0, fun a' => if a' = a then ((basisFn B j l p : ℝ) : ℂ) else 0)

section Low

variable {D : Type} [Fintype D] [DecidableEq D] {modes : Finset ℤ} {Q q : ℕ} (I : LowIndex D modes Q q)

def slotIndex : modes → LowSlot Q → D
  | n, .strain a b j l => I.strainSlot n a b j l
  | n, .velocity a j l => I.velocitySlot n a j l

def slotRow (σ : modes × LowSlot Q) : D → ℂ := fun d => if d = slotIndex I σ.1 σ.2 then 1 else 0

end Low

def sumSesq (s s' : Fin 3 → Fin 3 → ℂ) : ℂ := ∑ a : Fin 3, ∑ b : Fin 3, (starRingEnd ℂ) (s a b) * s' a b

def vecSesq (v v' : Fin 3 → ℂ) : ℂ := ∑ a : Fin 3, (starRingEnd ℂ) (v a) * v' a

def curlSesq (s s' : Fin 3 → Fin 3 → ℂ) : ℂ := ∑ i : Fin 3, (starRingEnd ℂ) (curlComp s i) * curlComp s' i

def matrixSesq (A : Matrix (Fin 12) (Fin 12) ℂ) (U U' : Fin 12 → ℂ) : ℂ :=
  ∑ i, ∑ j, (starRingEnd ℂ) (U i) * A i j * U' j

section Forms

open SteadyCert Assembly

variable {D : Type} [Fintype D] [DecidableEq D] {k N : ℕ} (c : FracCellData k N) (K : CellBox) (B : CellBases)
  (S : CellScalars) (Cl : CellClasses) {modes : Finset ℤ} {Q q : ℕ} (I : LowIndex D modes Q q)

def pairSesq (n n' : ℤ) (p : ℝ × ℝ) (U U' : (Fin 3 → Fin 3 → ℂ) × (Fin 3 → ℂ)) : ℂ :=
  waveForm (CellScalars.strainMode c (n - n') p) (CellScalars.curlGradMode c (n - n') p)
      (CellScalars.curlGradMode c (n' - n) p) U.1 U.2 U'.1 U'.2
    + (if n = n' then matrixSesq (S.localMatrix n p) (pairVec U.1 U.2) (pairVec U'.1 U'.2) else 0)

def pairForm : Matrix D D ℂ :=
  formOfRows (slotRow I)
    (fun σ σ' => ∫ p in K.rect, ((K.lineWeight p.1 * CellScalars.rHat K p : ℝ) : ℂ) *
      pairSesq c S σ.1 σ'.1 p (slotValue B σ.2 p) (slotValue B σ'.2 p))

open Classical in
def classForm : Matrix D D ℂ :=
  formOfRows (slotRow I)
    (fun σ σ' => if σ.1 = σ'.1 then
      ∑ i : Fin Cl.count, (if (σ.1 : ℤ) ∈ Cl.resolvedPart i then ((Cl.shareWeight i : ℝ) : ℂ) *
        ∫ p in K.rect, ((p.1 : ℝ) : ℂ) *
          (((Cl.strainDev i p : ℝ) : ℂ) * curlSesq (slotValue B σ.2 p).1 (slotValue B σ'.2 p).1
            + (((1 / 2) * Exterior.traceFreeConst * Cl.gradDev i p : ℝ) : ℂ) *
              (((S.splitLength : ℝ) : ℂ) * sumSesq (slotValue B σ.2 p).1 (slotValue B σ'.2 p).1
                + vecSesq (slotValue B σ.2 p).2 (slotValue B σ'.2 p).2 / ((S.splitLength : ℝ) : ℂ)))
        else 0)
      else 0)

def actuatorRow (i : Fin k) : D → ℂ :=
  fun d => ∑ σ : modes × LowSlot Q, slotRow I σ d *
    ∫ p in K.rect, ((K.lineWeight p.1 * CellScalars.rHat K p : ℝ) : ℂ) * (1 / 2 : ℂ) *
      entryPairing (slotValue B σ.2 p).1 (fun a b => modeMat c.order σ.1 (c.modelActuatorGrad i) p.1 p.2 a b)

def pinRow (i : Fin k) : D → ℂ :=
  fun d => ∑ σ : modes × LowSlot Q, slotRow I σ d *
    ∫ p in K.rect, ((K.lineWeight p.1 * CellScalars.rHat K p : ℝ) : ℂ) *
      entryPairing (slotValue B σ.2 p).1 (fun a b => modeMat c.order σ.1 (c.modelPinField i) p.1 p.2 a b)

def crossRow : Fin k ⊕ Fin k → D → ℂ
  | .inl i => actuatorRow c K B I i
  | .inr i => pinRow c K B I i

def localForm : Matrix (D ⊕ (Fin k ⊕ Fin k)) (D ⊕ (Fin k ⊕ Fin k)) ℂ :=
  Matrix.fromBlocks
    (energyForm K B I c.order S.energyWeight S.vorticityWeight S.tailShift - classForm K B S Cl I + pairForm c K B S I)
    (fun d x => (starRingEnd ℂ) (crossRow c K B I x d))
    (fun x d => crossRow c K B I x d)
    0

end Forms

def layoutIndex (L : CellLayout) : LowIndex L.Datum L.modes L.degCoef L.degSide where
  strainSlot := CellDatum.lowStrain
  velocitySlot := CellDatum.lowVelocity
  radialFaceRow := fun n e a b l => L.strainFaceRow n ⟨e.val, by omega⟩ a b l
  heightFaceRow := fun n e a b l => L.strainFaceRow n ⟨e.val + 2, by omega⟩ a b l

end CellEnergy

end CellCert

end Breakdown

end
end

section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellFormula

open SteadyCert Assembly CellAnalysis CellAnalysis.CellScalars

abbrev LowIndex := ℤ × Fin 3 × Fin 4 × ℕ × ℕ

def lowSupport (S : CellScalars) : Finset LowIndex :=
  S.resolved ×ˢ (Finset.univ ×ˢ (Finset.univ ×ˢ (Finset.range (S.degHigh + 1) ×ˢ Finset.range (S.degHigh + 1))))

abbrev LowSupp (S : CellScalars) := {i : LowIndex // i ∈ lowSupport S}

abbrev Aug (S : CellScalars) (k : ℕ) := LowSupp S ⊕ (Fin k ⊕ Fin k)

def rankOne {ι : Type} (s : ι → ℂ) : Matrix ι ι ℂ := fun e e' => (starRingEnd ℂ) (s e) * s e'

def linForm {ι : Type} [Fintype ι] (t U : ι → ℂ) : ℂ := ∑ e, t e * U e

section Synthesis

variable {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases)

def unitStrain (i : LowIndex) (n : ℤ) (p : ℝ × ℝ) : Fin 3 → Fin 3 → ℂ := fun a b =>
  if i.1 = n ∧ i.2.1 = a ∧ i.2.2.1.val = b.val then
    ((B.radialPoly i.2.2.2.1 p.1 * B.heightPoly i.2.2.2.2 p.2 : ℝ) : ℂ) else 0

def unitVelocity (i : LowIndex) (n : ℤ) (p : ℝ × ℝ) : Fin 3 → ℂ := fun a =>
  if i.1 = n ∧ i.2.1 = a ∧ i.2.2.1.val = 3 then
    ((B.radialPoly i.2.2.2.1 p.1 * B.heightPoly i.2.2.2.2 p.2 : ℝ) : ℂ) else 0

def synthStrain (U : Aug S k → ℂ) (n : ℤ) (p : ℝ × ℝ) : Fin 3 → Fin 3 → ℂ := fun a b =>
  ∑ i : LowSupp S, U (Sum.inl i) * unitStrain B i.1 n p a b

def synthVelocity (U : Aug S k → ℂ) (n : ℤ) (p : ℝ × ℝ) : Fin 3 → ℂ := fun a =>
  ∑ i : LowSupp S, U (Sum.inl i) * unitVelocity B i.1 n p a

def kappaPart (U : Aug S k → ℂ) (i : Fin k) : ℂ := U (Sum.inr (Sum.inl i))

def pinPart (U : Aug S k → ℂ) (i : Fin k) : ℂ := U (Sum.inr (Sum.inr i))

def yStrainOf (sAt : ℤ → ℝ × ℝ → Fin 3 → Fin 3 → ℂ) (vAt : ℤ → ℝ × ℝ → Fin 3 → ℂ) (κ ζ : Fin k → ℂ)
    (n : ℤ) (p : ℝ × ℝ) : Fin 3 → Fin 3 → ℂ := fun a b =>
  ((rHat K p : ℝ) : ℂ) *
    ((if n ∈ S.resolved ∪ S.band then ∑ n' ∈ S.resolved,
        waveActionStrain (strainMode c (n - n') p) (curlGradMode c (n - n') p) (sAt n' p) (vAt n' p) a b else 0)
      + (if n ∈ S.resolved then splitStrain (matAct (S.localMatrix n p) (pairVec (sAt n p) (vAt n p))) a b else 0)
      + ∑ i : Fin k, ((κ i / 2) * modeMat c.order n (c.modelActuatorGrad i) p.1 p.2 a b
          + ζ i * modeMat c.order n (c.modelPinField i) p.1 p.2 a b))

def yVelocityOf (sAt : ℤ → ℝ × ℝ → Fin 3 → Fin 3 → ℂ) (vAt : ℤ → ℝ × ℝ → Fin 3 → ℂ) (n : ℤ) (p : ℝ × ℝ) :
    Fin 3 → ℂ := fun b =>
  ((rHat K p : ℝ) : ℂ) *
    ((if n ∈ S.resolved ∪ S.band then ∑ n' ∈ S.resolved,
        waveActionVelocity (curlGradMode c (n' - n) p) (sAt n' p) b else 0)
      + (if n ∈ S.resolved then splitVelocity (matAct (S.localMatrix n p) (pairVec (sAt n p) (vAt n p))) b else 0))

def yFoldedOf (sAt : ℤ → ℝ × ℝ → Fin 3 → Fin 3 → ℂ) (vAt : ℤ → ℝ × ℝ → Fin 3 → ℂ) (κ ζ : Fin k → ℂ)
    (n : ℤ) (p : ℝ × ℝ) : Fin 3 → Fin 3 → ℂ :=
  if n ∈ S.resolved then yStrainOf c K S sAt vAt κ ζ n p
  else foldVelocity (azimuth c.order n) p.1 (yStrainOf c K S sAt vAt κ ζ n p) (yVelocityOf c K S sAt vAt n p)

def yCoef (U : Aug S k → ℂ) (n : ℤ) (j l : ℕ) (a b : Fin 3) : ℂ :=
  B.coef K (fun p => yFoldedOf c K S (synthStrain S B U) (synthVelocity S B U) (kappaPart S U) (pinPart S U) n p a b) j l

def yVelCoef (U : Aug S k → ℂ) (n : ℤ) (j l : ℕ) (a : Fin 3) : ℂ :=
  B.coef K (fun p => yVelocityOf c K S (synthStrain S B U) (synthVelocity S B U) n p a) j l

open Classical in
def yVec (n : ℤ) (j l : ℕ) (a b : Fin 3) : Aug S k → ℂ := fun e => yCoef c K S B (Pi.single e 1) n j l a b

def symVec (n : ℤ) (j l : ℕ) (a b : Fin 3) : Aug S k → ℂ := fun e =>
  (yVec c K S B n j l a b e + yVec c K S B n j l b a e) / 2

def antiVec (n : ℤ) (j l : ℕ) (a b : Fin 3) : Aug S k → ℂ := fun e =>
  (yVec c K S B n j l a b e - yVec c K S B n j l b a e) / 2

open Classical in
def velVec (n : ℤ) (j l : ℕ) (a : Fin 3) : Aug S k → ℂ := fun e => yVelCoef c K S B (Pi.single e 1) n j l a

end Synthesis

section Pieces

variable {k N slots : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases)
  (R : CellRows N slots k)

def nearMatrix : Matrix (Aug S k) (Aug S k) ℂ :=
  (∑ n ∈ R.yModes, ∑ j ∈ Finset.range (S.degNear + 1), ∑ l ∈ Finset.range (S.degNear + 1),
    if n ∉ S.resolved ∨ S.degHigh < max j l then
      ∑ a : Fin 3, ∑ b : Fin 3,
        (((1 / S.symWeight n j l : ℝ) : ℂ) • rankOne (symVec c K S B n j l a b)
          + ((1 / S.antiWeight n j l : ℝ) : ℂ) • rankOne (antiVec c K S B n j l a b))
    else 0)
  + ∑ n ∈ S.resolved, ∑ j ∈ Finset.range (S.degNear + 1), ∑ l ∈ Finset.range (S.degNear + 1),
    if S.degHigh ≤ max j l then
      ∑ a : Fin 3, ((1 / S.velWeight n j l : ℝ) : ℂ) • rankOne (velVec c K S B n j l a)
    else 0

def rowCouplingCoef (a : Fin N) (n' : ℤ) (j l : ℕ) (i q : Fin 3) : ℂ :=
  B.coef K (fun p => rowCouplingFolded c K S R a n' p i q) j l

def rowCouplingVelCoef (a : Fin N) (n' : ℤ) (j l : ℕ) (i : Fin 3) : ℂ :=
  B.coef K (fun p => rowCouplingVelocity c K R a n' p i) j l

def rowYVec (a : Fin N) : Aug S k → ℂ := fun e =>
  (∑ n' ∈ S.resolved ∪ S.band, ∑ j ∈ Finset.range (S.degNear + 1), ∑ l ∈ Finset.range (S.degNear + 1),
    if n' ∉ S.resolved ∨ S.degHigh < max j l then
      ∑ i : Fin 3, ∑ q : Fin 3,
        (symVec c K S B n' j l i q e *
            (starRingEnd ℂ) ((rowCouplingCoef c K S B R a n' j l i q + rowCouplingCoef c K S B R a n' j l q i) / 2)
              / (S.symWeight n' j l : ℂ)
          + antiVec c K S B n' j l i q e *
            (starRingEnd ℂ) ((rowCouplingCoef c K S B R a n' j l i q - rowCouplingCoef c K S B R a n' j l q i) / 2)
              / (S.antiWeight n' j l : ℂ))
    else 0)
  + ∑ n' ∈ S.resolved, ∑ j ∈ Finset.range (S.degNear + 1), ∑ l ∈ Finset.range (S.degNear + 1),
    if S.degHigh ≤ max j l then
      ∑ i : Fin 3, velVec c K S B n' j l i e * (starRingEnd ℂ) (rowCouplingVelCoef c K B R a n' j l i)
        / (S.velWeight n' j l : ℂ)
    else 0

open Classical in
def augToFar : Aug S k → LowIndex ⊕ (Fin k ⊕ Fin k) := Sum.elim (fun i => Sum.inl i.1) Sum.inr

open Classical in
def farMatrix : Matrix (Aug S k) (Aug S k) ℂ := fun e e' =>
  if (∀ i, e = Sum.inl i → i.1 ∈ R.farSupport) ∧ (∀ i, e' = Sum.inl i → i.1 ∈ R.farSupport) then
    R.farKernel (augToFar S e) (augToFar S e') else 0

end Pieces

section RowFunctional

variable {k N slots : ℕ} (c : FracCellData k N) (α : ℝ)

def rowModeVec (a : Fin N) (n : ℤ) (p : ℝ × ℝ) : Fin 3 → ℂ := modeVec c.order n (c.row a) p.1 p.2

def rowModeGrad (a : Fin N) (n : ℤ) (p : ℝ × ℝ) : Fin 3 → Fin 3 → ℂ :=
  modeMat c.order n (fun y => fderiv ℝ (c.row a) y) p.1 p.2

def pairC (x y : Fin 3 → ℂ) : ℂ := ∑ i : Fin 3, x i * (starRingEnd ℂ) (y i)

def frameY (p : ℝ × ℝ) : Fin 3 → ℂ := ![(p.1 : ℂ), 0, (p.2 : ℂ)]

def frameTurnY (p : ℝ × ℝ) : Fin 3 → ℂ := ![0, (p.1 : ℂ), 0]

def turnC (v : Fin 3 → ℂ) : Fin 3 → ℂ := ![-v 1, v 0, 0]

def basisVal (B : CellBases) (j l : ℕ) (p : ℝ × ℝ) : ℂ := ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ)

def strainRowCoef (K : CellBox) (B : CellBases) (R : CellRows N slots k) (a : Fin N) (n : ℤ) (a' b' : Fin 3)
    (j l : ℕ) : ℂ :=
  ∑ m ∈ R.rowModes, ∫ p in K.rect, (p.1 : ℂ) * basisVal B j l p *
    ((if m = n then
        ((1 / (2 * α) : ℝ) : ℂ) * frameY p b' * (starRingEnd ℂ) (rowModeVec c a m p a')
          + (c.modelRate : ℂ) * frameTurnY p b' * (starRingEnd ℂ) (rowModeVec c a m p a')
          + (c.splitVisc : ℂ) * (starRingEnd ℂ) (rowModeGrad c a m p a' b')
      else 0)
      + pairC (crossC (fun i => (CellCert.permSign i b' a' : ℂ)) (modeVec c.order (m - n) c.modelVelocity p.1 p.2))
          (rowModeVec c a m p))

def velocityRowCoef (K : CellBox) (B : CellBases) (R : CellRows N slots k) (a : Fin N) (n : ℤ) (a' : Fin 3)
    (j l : ℕ) : ℂ :=
  ∑ m ∈ R.rowModes, ∫ p in K.rect, (p.1 : ℂ) * basisVal B j l p *
    ((if m = n then
        ((1 - 1 / (2 * α) : ℝ) : ℂ) * (starRingEnd ℂ) (rowModeVec c a m p a')
          - (c.modelRate : ℂ) * pairC (turnC (Pi.single a' 1)) (rowModeVec c a m p)
      else 0)
      + pairC (crossC (modeVec c.order (m - n) c.modelCurl p.1 p.2) (Pi.single a' 1)) (rowModeVec c a m p))

def segmentTrace (S : FaceSegment) (f : ℝ × ℝ → ℂ) (d : ℕ) : ℂ :=
  S.moment false f (CellBox.radialDeriv f) (CellBox.heightDeriv f) d

def gradSideRowCoef (L : CellLayout) (a : Fin N) (n : ℤ) (s : Fin L.segCount) (a' : Fin 3) (d : ℕ) : ℂ :=
  -(c.splitVisc : ℂ) * edgeSign (L.segment s).level (L.segment s).other *
    (if (L.segment s).radial then ((L.segment s).level : ℂ) else 1) *
    (starRingEnd ℂ) (segmentTrace (L.segment s) (fun p => rowModeVec c a n p a') d)

def presSideRowCoef (L : CellLayout) (a : Fin N) (n : ℤ) (s : Fin L.presCount) (d : ℕ) : ℂ :=
  edgeSign (L.presSegment s).level (L.presSegment s).other *
    (if (L.presSegment s).radial then ((L.presSegment s).level : ℂ) else 1) *
    (starRingEnd ℂ) (segmentTrace (L.presSegment s)
      (fun p => rowModeVec c a n p (if (L.presSegment s).radial then 0 else 2)) d)

def segmentNormal (L : CellLayout) (s : Fin L.segCount) : Fin 3 := if (L.segment s).radial then 0 else 2

def sideNormal (e : Fin 4) : Fin 3 := if e.val < 2 then 0 else 2

def faceLevel (L : CellLayout) (e : Fin 4) : ℝ :=
  if e.val = 0 then L.box.r₁ else if e.val = 1 then L.box.r₂ else if e.val = 2 then L.box.z₁ else L.box.z₂

def faceOther (L : CellLayout) (e : Fin 4) : ℝ :=
  if e.val < 2 then L.box.r₁ + L.box.r₂ - faceLevel L e else L.box.z₁ + L.box.z₂ - faceLevel L e

def faceRowCoef (L : CellLayout) (a : Fin N) (n : ℤ) (e : Fin 4) (l : ℕ) : ℂ :=
  if e.val < 2 then
    ∫ z in Set.Icc L.box.z₁ L.box.z₂, rowModeVec c a n (faceLevel L e, z) 0 * ((L.bases.heightPoly l z : ℝ) : ℂ)
  else
    ∫ r in Set.Icc L.box.r₁ L.box.r₂, ((L.box.lineWeight r * L.bases.radialPoly l r : ℝ) : ℂ) *
      rowModeVec c a n (r, faceLevel L e) 2

def normalFaceRowData (L : CellLayout) (a : Fin N) : L.Datum → ℂ := fun d =>
  ∑ n : L.modes, ∑ e : Fin 4, ∑ l : Fin (L.degSide + 1),
    if e.val = 0 ∧ L.box.r₁ = 0 then 0 else
      -(c.splitVisc : ℂ) * edgeSign (faceLevel L e) (faceOther L e) *
        (if e.val < 2 then (faceLevel L e : ℂ) else 1) * (starRingEnd ℂ) (faceRowCoef c L a n e l) *
          L.strainFaceRow n e (sideNormal e) (sideNormal e) l d

def layoutRowData (L : CellLayout) (R : CellRows N slots k) (a : Fin N) : L.Datum → ℂ := fun d =>
  Sum.elim (fun i => strainRowCoef c α L.box L.bases R a i.1.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2)
  (Sum.elim (fun i => velocityRowCoef c α L.box L.bases R a i.1.1 i.2.1 i.2.2.1 i.2.2.2)
  (Sum.elim (fun _ => 0)
  (Sum.elim (fun i => if i.2.2.1 = segmentNormal L i.2.1 then 0 else gradSideRowCoef c L a i.1.1 i.2.1 i.2.2.1 i.2.2.2)
  (Sum.elim (fun i => presSideRowCoef c L a i.1.1 i.2.1 i.2.2)
  (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 0))))))) d
    + normalFaceRowData c L a d

def layoutRowKappa (a : Fin N) (i : Fin k) : ℝ :=
  (∫ y, inner ℝ (c.modelActuator i y) (c.row a y)) / (4 * Real.pi)

end RowFunctional

structure CellFormulaInputs (k N : ℕ) (S : CellScalars) where
  D : Type
  dataFintype : Fintype D
  dataDecEq : DecidableEq D
  skeletonCount : ℕ
  interiorCount : ℕ
  coordToData : (Fin skeletonCount ⊕ Fin interiorCount → ℝ) → (D → ℂ)
  trueData : FieldTuple k → D → ℂ
  skeleton : FieldTuple k → Fin skeletonCount → ℝ
  interior : FieldTuple k → Fin interiorCount → ℝ
  lowEntry : LowSupp S → Option D
  rowData : Fin N → D → ℂ
  rowKappa : Fin N → Fin k → ℝ
  localForm : Matrix (D ⊕ (Fin k ⊕ Fin k)) (D ⊕ (Fin k ⊕ Fin k)) ℂ

namespace CellFormulaInputs

variable {k N slots : ℕ} {S : CellScalars} (F : CellFormulaInputs k N S) (c : FracCellData k N) (K : CellBox)
  (B : CellBases) (R : CellRows N slots k)

abbrev Coord := Fin F.skeletonCount ⊕ Fin F.interiorCount ⊕ Fin k ⊕ Fin k

def dataVec (u : F.D → ℂ) (κ ζ : Fin k → ℝ) : F.D ⊕ (Fin k ⊕ Fin k) → ℂ :=
  Sum.elim u (Sum.elim (fun i => ((κ i : ℝ) : ℂ)) (fun i => ((ζ i : ℝ) : ℂ)))

def augOfData (u : F.D → ℂ) (κ ζ : Fin k → ℝ) : Aug S k → ℂ :=
  Sum.elim (fun i => (F.lowEntry i).elim 0 u) (Sum.elim (fun i => ((κ i : ℝ) : ℂ)) (fun i => ((ζ i : ℝ) : ℂ)))

def rowValue (a : Fin N) (u : F.D → ℂ) (κ : Fin k → ℝ) : ℝ :=
  (letI := F.dataFintype; ∑ d : F.D, F.rowData a d * u d).re + ∑ i : Fin k, κ i * F.rowKappa a i

def residualValue (a : Fin N) (u : F.D → ℂ) (κ ζ : Fin k → ℝ) : ℝ :=
  F.rowValue a u κ - (letI := F.dataFintype; letI := F.dataDecEq;
    (linForm (rowYVec c K S B R a) (F.augOfData u κ ζ)).re)

def formulaValue (w : F.Coord → ℝ) : ℝ :=
  letI := F.dataFintype; letI := F.dataDecEq;
  let u := F.coordToData (fun e => w (Sum.elim (fun s => Sum.inl s) (fun t => Sum.inr (Sum.inl t)) e))
  let κ : Fin k → ℝ := fun i => c.splitVisc * w (Sum.inr (Sum.inr (Sum.inl i)))
  let ζ : Fin k → ℝ := fun i => c.splitVisc * w (Sum.inr (Sum.inr (Sum.inr i)))
  (quadFormValue F.localForm (F.dataVec u κ ζ)
      - quadFormValue (nearMatrix c K S B R) (F.augOfData u κ ζ)
      - quadFormValue (farMatrix S R) (F.augOfData u κ ζ) / R.farShare
      + ∑ b : Fin R.reducerCount, (∑ a ∈ R.rowSet, R.reducer b a * F.residualValue c K B R a u κ ζ) ^ 2)
    / c.splitVisc

def exactFormula : Matrix F.Coord F.Coord ℝ := fun e e' =>
  (F.formulaValue c K B R (Pi.single e 1 + Pi.single e' 1)
    - F.formulaValue c K B R (Pi.single e 1) - F.formulaValue c K B R (Pi.single e' 1)) / 2

end CellFormulaInputs

section Canonical

variable {k N slots : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses)
  (R : CellRows N slots k) (L : CellLayout) (P : ParamData L.Datum) (α : ℝ) (g : GaugeShift k)

def skeletonCoords : Finset (L.Datum × Fin 2) := Finset.univ.filter (fun p => p.1 ∈ P.skeleton)

def interiorCoords : Finset (L.Datum × Fin 2) := Finset.univ.filter (fun p => p.1 ∈ P.interiorSet)

def embedCoords (w : Fin (skeletonCoords L P).card ⊕ Fin (interiorCoords L P).card → ℝ) : L.Datum × Fin 2 → ℝ :=
  fun p => if h : p ∈ skeletonCoords L P then w (Sum.inl ((skeletonCoords L P).equivFin ⟨p, h⟩))
    else if h' : p ∈ interiorCoords L P then w (Sum.inr ((interiorCoords L P).equivFin ⟨p, h'⟩)) else 0

def canonicalInputs : CellFormulaInputs k N S where
  D := L.Datum
  dataFintype := inferInstance
  dataDecEq := inferInstance
  skeletonCount := (skeletonCoords L P).card
  interiorCount := (interiorCoords L P).card
  coordToData := fun w => P.param (L.realCoord (embedCoords L P w))
  trueData := fun x => L.shiftedData g x
  skeleton := fun x i => L.realPart (L.shiftedData g x) ((skeletonCoords L P).equivFin.symm i).1
  interior := fun x i => L.realPart (L.shiftedData g x) ((interiorCoords L P).equivFin.symm i).1
  lowEntry := fun i => L.lowEntry i.1
  rowData := layoutRowData c α L R
  rowKappa := layoutRowKappa c
  localForm := CellEnergy.localForm c K B S Cl (CellEnergy.layoutIndex L)

end Canonical

end CellFormula

end CellCert

end Breakdown

end
end

section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellCoordinates

open SteadyCert Assembly CellAnalysis CellFormula _root_.Breakdown.CellCert.Finite

open Classical in
def systemSkeletonCoords (L : CellLayout) (P : ParamData L.Datum) : Finset (L.Datum × Fin 2) :=
  (skeletonCoords L P).filter L.IsSystemCoord

open Classical in
def systemInteriorCoords (L : CellLayout) (P : ParamData L.Datum) : Finset (L.Datum × Fin 2) :=
  (interiorCoords L P).filter L.IsSystemCoord

def systemVector (L : CellLayout) (P : ParamData L.Datum) (s : Fin (systemSkeletonCoords L P).card → ℝ)
    (ξ : Fin (systemInteriorCoords L P).card → ℝ) : L.Datum × Fin 2 → ℝ := fun p =>
  if h : p ∈ systemSkeletonCoords L P then s ((systemSkeletonCoords L P).equivFin ⟨p, h⟩)
  else if h' : p ∈ systemInteriorCoords L P then ξ ((systemInteriorCoords L P).equivFin ⟨p, h'⟩) else 0

def IsPressureDatum (L : CellLayout) (d : L.Datum) : Prop :=
  Sum.elim (fun _ => False) (Sum.elim (fun _ => False) (Sum.elim (fun _ => False) (Sum.elim (fun _ => False)
    (Sum.elim (fun _ => True) (fun _ => False))))) d

open Classical in
def presetScale (L : CellLayout) (visc : ℝ) (d : L.Datum) : ℝ := if IsPressureDatum L d then visc else 1

def expandedCoords (L : CellLayout) (P : ParamData L.Datum) (visc : ℝ) (s : Fin (systemSkeletonCoords L P).card → ℝ)
    (ξ : Fin (systemInteriorCoords L P).card → ℝ) :
    Fin (skeletonCoords L P).card ⊕ Fin (interiorCoords L P).card → ℝ :=
  Sum.elim
    (fun i => presetScale L visc ((skeletonCoords L P).equivFin.symm i).1.1 *
      L.expandSystem (systemVector L P s ξ) ((skeletonCoords L P).equivFin.symm i).1)
    (fun j => presetScale L visc ((interiorCoords L P).equivFin.symm j).1.1 *
      L.expandSystem (systemVector L P s ξ) ((interiorCoords L P).equivFin.symm j).1)

structure CellCoords (k slots : ℕ) where
  layout : CellLayout
  param : ParamData layout.Datum
  selection : Fin param.relCount → layout.RelIndex
  Tmap : Matrix (Fin (systemSkeletonCoords layout param).card) (Fin slots) ℝ
  gaugeSpec : GaugeSpec layout
  gaugeLeft : FieldTuple k → ℝ
  gaugeRight : FieldTuple k → ℝ
  given : Matrix (Fin (systemSkeletonCoords layout param).card ⊕ Fin k ⊕ Fin k)
    (Fin (systemSkeletonCoords layout param).card ⊕ Fin k ⊕ Fin k) ℝ

namespace CellCoords

variable {k slots : ℕ} (C : CellCoords k slots)

def restrictState (visc : ℝ) (kappaSlot : Fin k → Fin slots) (w : Fin slots ⊕ Fin k → ℝ) :
    Fin (systemSkeletonCoords C.layout C.param).card ⊕ Fin k ⊕ Fin k → ℝ :=
  Sum.elim (fun j => ∑ i, C.Tmap j i * w (Sum.inl i))
    (Sum.elim (fun i => w (Sum.inl (kappaSlot i)) / visc) (fun i => w (Sum.inr i) / visc))

def formula {N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses)
    (R : CellRows N slots k) (α : ℝ) : CellFormulaInputs k N S :=
  canonicalInputs c K S B Cl R C.layout C.param α (C.layout.gaugeShiftOf C.gaugeLeft C.gaugeRight)

end CellCoords

end CellCoordinates

end CellCert

end Breakdown

end
end

section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly

namespace CellBox

variable (K : CellBox)

def radialTail (B : CellBases) (D : ℕ) (g : ℝ → ℂ) : ℝ :=
  (∫ r in Set.Icc K.r₁ K.r₂, K.lineWeight r * ‖g r‖ ^ 2)
    - ∑ j' ∈ Finset.range (D + 1),
        ‖∫ r in Set.Icc K.r₁ K.r₂, (K.lineWeight r : ℂ) * g r * (B.radialPoly j' r : ℂ)‖ ^ 2

def heightTail (B : CellBases) (D : ℕ) (g : ℝ → ℂ) : ℝ :=
  (∫ z in Set.Icc K.z₁ K.z₂, ‖g z‖ ^ 2)
    - ∑ l' ∈ Finset.range (D + 1), ‖∫ z in Set.Icc K.z₁ K.z₂, g z * (B.heightPoly l' z : ℂ)‖ ^ 2

end CellBox

structure TailFamily (I O : Type) [Fintype I] [Fintype O] where
  dim : I → ℕ
  mult : (i : I) → O → Fin (dim i) → ℝ × ℝ → ℝ → ℂ
  inModes : Finset ℤ
  outModes : O → Finset ℤ
  outWeight : O → ℝ
  inputDeg : I → ℕ
  radialBound : I → ℕ → ℝ
  heightBound : I → ℕ → ℝ

namespace TailFamily

variable {I O : Type} [Fintype I] [Fintype O] (T : TailFamily I O)

def radialTotal : ℝ := ∑ i, ∑ j ∈ Finset.range (T.inputDeg i + 1), T.radialBound i j

def heightTotal : ℝ := ∑ i, ∑ l ∈ Finset.range (T.inputDeg i + 1), T.heightBound i l

end TailFamily

structure FarGroupBounds (I : Type) where
  radialBound : I → ℕ → ℝ
  heightBound : I → ℕ → ℝ

structure FarMajorantData where
  strainGroup : FarGroupBounds (Fin 2)
  velocityGroup : FarGroupBounds Unit
  bandGroup : FarGroupBounds Unit
  strainWeight : ℝ
  resolvedVelocityWeight : ℝ
  bandVelocityWeight : ℝ
  share : ℝ
  turnBound : ℝ
  strainFloor : ℝ
  velocityFloor : ℝ

namespace CellScalars

variable {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars)

def strainAt (p : ℝ × ℝ) (θ : ℝ) : Fin 3 → Fin 3 → ℂ :=
  fun a b => (frameMat θ (c.modelStrain (cylPoint p.1 θ p.2)) a b : ℂ)

def curlGradAt (p : ℝ × ℝ) (θ : ℝ) : Fin 3 → Fin 3 → ℂ :=
  fun a b => (frameMat θ (c.modelCurlGrad (cylPoint p.1 θ p.2)) a b : ℂ)

def unitVec3 (c' : Fin 3) : Fin 3 → ℂ := fun a => if a = c' then 1 else 0

def unitMat (e : Fin 9) : Fin 3 → Fin 3 → ℂ := fun a b => if 3 * a.val + b.val = e.val then 1 else 0

def strainGroupFamily (F : FarMajorantData) : TailFamily (Fin 2) (Fin 3 × Fin 3) where
  dim := fun _ => 3
  mult := fun i o c' p θ => ((rHat K p : ℝ) : ℂ) *
    (if i = 0 then -curlAdj (matVec (strainAt c p θ) (unitVec3 c')) o.1 o.2
      else (1 / 2 : ℂ) * couplingMap (curlGradAt c p θ) (unitVec3 c') o.1 o.2)
  inModes := S.resolved
  outModes := fun _ => S.resolved ∪ S.band
  outWeight := fun _ => F.strainWeight
  inputDeg := fun i => if i = 0 then S.degHigh else S.degHigh - 1
  radialBound := F.strainGroup.radialBound
  heightBound := F.strainGroup.heightBound

def velocityGroupFamily (F : FarMajorantData) : TailFamily Unit (Fin 3) where
  dim := fun _ => 9
  mult := fun _ o e p θ => ((rHat K p : ℝ) : ℂ) * waveActionVelocity (curlGradAt c p θ) (unitMat e) o
  inModes := S.resolved
  outModes := fun _ => S.resolved
  outWeight := fun _ => F.resolvedVelocityWeight
  inputDeg := fun _ => S.degHigh
  radialBound := F.velocityGroup.radialBound
  heightBound := F.velocityGroup.heightBound

def bandGroupFamily (F : FarMajorantData) : TailFamily Unit (Fin 3) where
  dim := fun _ => 9
  mult := fun _ o e p θ => ((p.1 * rHat K p : ℝ) : ℂ) * waveActionVelocity (curlGradAt c p θ) (unitMat e) o
  inModes := S.resolved
  outModes := fun _ => S.band
  outWeight := fun _ => F.bandVelocityWeight
  inputDeg := fun _ => S.degHigh
  radialBound := F.bandGroup.radialBound
  heightBound := F.bandGroup.heightBound

def lowStrainCoef (u : (ℤ × Fin 3 × Fin 4 × ℕ × ℕ) ⊕ (Fin k ⊕ Fin k) → ℂ) (n : ℤ) (j l : ℕ) :
    Fin 3 → Fin 3 → ℂ := fun a b => u (Sum.inl (n, a, ⟨b.val, by omega⟩, j, l))

def lowVelocityCoef (u : (ℤ × Fin 3 × Fin 4 × ℕ × ℕ) ⊕ (Fin k ⊕ Fin k) → ℂ) (n : ℤ) (j l : ℕ) : Fin 3 → ℂ :=
  fun a => u (Sum.inl (n, a, 3, j, l))

def groupWeight {I O : Type} [Fintype I] [Fintype O] (T : TailFamily I O) (i : I) (j l : ℕ) : ℝ :=
  if j ≤ T.inputDeg i ∧ l ≤ T.inputDeg i then T.radialTotal * T.radialBound i j + T.heightTotal * T.heightBound i l
  else 0

def farMajorantForm (F : FarMajorantData) (u : (ℤ × Fin 3 × Fin 4 × ℕ × ℕ) ⊕ (Fin k ⊕ Fin k) → ℂ) : ℝ :=
  ∑ n ∈ S.resolved, ∑ j ∈ Finset.range (S.degHigh + 1), ∑ l ∈ Finset.range (S.degHigh + 1),
    ((groupWeight (velocityGroupFamily c K S F) () j l
        + (if S.band = ∅ then 0 else groupWeight (bandGroupFamily c K S F) () j l))
        * sumSq (lowStrainCoef u n j l)
      + groupWeight (strainGroupFamily c K S F) 0 j l * curlSq (lowStrainCoef u n j l)
      + groupWeight (strainGroupFamily c K S F) 1 j l * vecSq (lowVelocityCoef u n j l))

end CellScalars

namespace CellScalars

variable {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars)

def rowSquareUpTo (B : CellBases) {slots : ℕ} (R : CellRows N slots k) (E : ℕ) (μ : Fin N → ℝ) : ℝ :=
  (∑ n' ∈ S.resolved ∪ S.band, ∑ j ∈ Finset.range (E + 1), ∑ l ∈ Finset.range (E + 1),
    if S.degNear < max j l then
      (sigmaWeightedPair
        (fun i q => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => rowCouplingFolded c K S R a n' p i q) j l)
        (fun i q => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => rowCouplingFolded c K S R a n' p i q) j l)
        (S.symWeight n' j l) (S.antiWeight n' j l)).re
    else 0)
  + ∑ n' ∈ S.resolved, ∑ j ∈ Finset.range (E + 1), ∑ l ∈ Finset.range (E + 1),
    if S.degNear < max j l then
      vecSq (fun i => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => rowCouplingVelocity c K R a n' p i) j l)
        / S.velWeight n' j l
    else 0

end CellScalars

end CellAnalysis

namespace CellCoordinates

open SteadyCert Assembly CellAnalysis CellFormula

inductive SkeletonKey where
  | velocity (n : ℤ) (radial : Bool) (level lo hi : ℝ) (test : ℕ → ℕ → ℝ) (a : Fin 3) (d : ℕ)
  | gradient (n : ℤ) (radial : Bool) (level lo hi : ℝ) (test : ℕ → ℕ → ℝ) (a : Fin 3) (d : ℕ)
  | pressure (n : ℤ) (radial : Bool) (level lo hi : ℝ) (test : ℕ → ℕ → ℝ) (d : ℕ)
  | corner (n : ℤ) (point : ℝ × ℝ) (a : Fin 3)
  | stream (point : ℝ × ℝ)
  | private_

def keyOf (L : CellLayout) : L.Datum → SkeletonKey :=
  Sum.elim (fun _ => SkeletonKey.private_) (Sum.elim (fun _ => SkeletonKey.private_)
    (Sum.elim (fun q => SkeletonKey.velocity (q.1 : ℤ) (L.segment q.2.1).radial (L.segment q.2.1).level
        (L.segment q.2.1).lo (L.segment q.2.1).hi (L.segment q.2.1).testCoef q.2.2.1 q.2.2.2)
      (Sum.elim (fun q => SkeletonKey.gradient (q.1 : ℤ) (L.segment q.2.1).radial (L.segment q.2.1).level
          (L.segment q.2.1).lo (L.segment q.2.1).hi (L.segment q.2.1).testCoef q.2.2.1 q.2.2.2)
        (Sum.elim (fun q => SkeletonKey.pressure (q.1 : ℤ) (L.presSegment q.2.1).radial (L.presSegment q.2.1).level
            (L.presSegment q.2.1).lo (L.presSegment q.2.1).hi (L.presSegment q.2.1).testCoef q.2.2)
          (Sum.elim (fun q => SkeletonKey.corner (q.1 : ℤ) (L.corner q.2.1) q.2.2)
            (Sum.elim (fun c => SkeletonKey.stream (L.corner c)) (fun _ => SkeletonKey.private_)))))))

def pressurePositions (L : CellLayout) : L.Datum → List (ℝ × Bool) :=
  Sum.elim (fun _ => []) (Sum.elim (fun _ => []) (Sum.elim (fun _ => []) (Sum.elim (fun _ => [])
    (Sum.elim (fun q => if (L.presSegment q.2.1).radial then
        [((L.presSegment q.2.1).level, decide ((L.presSegment q.2.1).level ≠ L.box.r₁))]
      else [((L.presSegment q.2.1).lo, decide ((L.presSegment q.2.1).lo = L.box.r₂)),
        ((L.presSegment q.2.1).hi, decide ((L.presSegment q.2.1).hi = L.box.r₂))])
      (fun _ => [])))))

def rowEntries {slots : ℕ} (parts : List (Fin slots × ℝ)) (i' : Fin slots) : ℝ :=
  (parts.map (fun p => if p.1 = i' then p.2 else 0)).sum

def SegmentSplit : SkeletonKey → List (SkeletonKey × ℝ) → Prop
  | SkeletonKey.velocity n rad lev lo hi t a d, parts => ∃ mid, lo < mid ∧ mid < hi ∧
      (∀ p ∈ parts, ∃ lo' hi' t' d', p.1 = SkeletonKey.velocity n rad lev lo' hi' t' a d' ∧
        ((lo' = lo ∧ hi' = mid) ∨ (lo' = mid ∧ hi' = hi))) ∧
      (∀ lo' hi', ((lo' = lo ∧ hi' = mid) ∨ (lo' = mid ∧ hi' = hi)) → ∀ s ∈ Set.Icc lo' hi',
        (∑ i ∈ Finset.range (d + 1), t d i * s ^ i) =
          (parts.map (fun p => match p.1 with
            | SkeletonKey.velocity _ _ _ lo'' hi'' t'' _ d'' =>
                if lo'' = lo' ∧ hi'' = hi' then p.2 * ∑ i ∈ Finset.range (d'' + 1), t'' d'' i * s ^ i else 0
            | _ => 0)).sum)
  | SkeletonKey.gradient n rad lev lo hi t a d, parts => ∃ mid, lo < mid ∧ mid < hi ∧
      (∀ p ∈ parts, ∃ lo' hi' t' d', p.1 = SkeletonKey.gradient n rad lev lo' hi' t' a d' ∧
        ((lo' = lo ∧ hi' = mid) ∨ (lo' = mid ∧ hi' = hi))) ∧
      (∀ lo' hi', ((lo' = lo ∧ hi' = mid) ∨ (lo' = mid ∧ hi' = hi)) → ∀ s ∈ Set.Icc lo' hi',
        (∑ i ∈ Finset.range (d + 1), t d i * s ^ i) =
          (parts.map (fun p => match p.1 with
            | SkeletonKey.gradient _ _ _ lo'' hi'' t'' _ d'' =>
                if lo'' = lo' ∧ hi'' = hi' then p.2 * ∑ i ∈ Finset.range (d'' + 1), t'' d'' i * s ^ i else 0
            | _ => 0)).sum)
  | SkeletonKey.pressure n rad lev lo hi t d, parts => ∃ mid, lo < mid ∧ mid < hi ∧
      (∀ p ∈ parts, ∃ lo' hi' t' d', p.1 = SkeletonKey.pressure n rad lev lo' hi' t' d' ∧
        ((lo' = lo ∧ hi' = mid) ∨ (lo' = mid ∧ hi' = hi))) ∧
      (∀ lo' hi', ((lo' = lo ∧ hi' = mid) ∨ (lo' = mid ∧ hi' = hi)) → ∀ s ∈ Set.Icc lo' hi',
        (∑ i ∈ Finset.range (d + 1), t d i * s ^ i) =
          (parts.map (fun p => match p.1 with
            | SkeletonKey.pressure _ _ _ lo'' hi'' t'' d'' =>
                if lo'' = lo' ∧ hi'' = hi' then p.2 * ∑ i ∈ Finset.range (d'' + 1), t'' d'' i * s ^ i else 0
            | _ => 0)).sum)
  | _, _ => False

open Classical in
def streamEval (val : SkeletonKey → ℝ) (q : ℝ × ℝ) : ℝ :=
  if q.1 = 0 ∨ q.2 = 0 then 0 else val (SkeletonKey.stream q)

def FluxSplit : SkeletonKey → List (SkeletonKey × ℝ) → Prop
  | SkeletonKey.velocity n rad lev lo hi t a d, parts =>
      n = 0 ∧ a = (if rad then 0 else 2) ∧
      (∀ p ∈ parts, (∃ lo' hi' t' a' d', p.1 = SkeletonKey.velocity 0 rad lev lo' hi' t' a' d') ∨
        ∃ q, p.1 = SkeletonKey.stream q) ∧
      ∃ mid, lo < mid ∧ mid < hi ∧
      ∃ (th : Bool → ℕ → ℕ → ℝ) (D : ℕ) (e : Bool → ℕ → ℝ) (c0 c1 : Bool → ℝ),
        (∀ b : Bool, ∀ s ∈ Set.Icc (if b then mid else lo) (if b then hi else mid),
          (∑ i ∈ Finset.range (d + 1), t d i * s ^ i) =
            ∑ d' ∈ Finset.range (D + 1), e b d' * ∑ i ∈ Finset.range (d' + 1), th b d' i * s ^ i) ∧
        (∀ b : Bool, ∀ s ∈ Set.Icc (if b then mid else lo) (if b then hi else mid),
          (if rad then (1 : ℝ) else s) = c0 b * th b 0 0 + (if rad then 0 else c1 b * (th b 1 0 + th b 1 1 * s))) ∧
        ∀ val : SkeletonKey → ℝ,
          (∀ b : Bool,
            if rad then
              lev * c0 b * val (SkeletonKey.velocity 0 rad lev (if b then mid else lo) (if b then hi else mid) (th b) a 0) =
                streamEval val (lev, if b then mid else lo) - streamEval val (lev, if b then hi else mid)
            else
              c0 b * val (SkeletonKey.velocity 0 rad lev (if b then mid else lo) (if b then hi else mid) (th b) a 0)
                + c1 b * val (SkeletonKey.velocity 0 rad lev (if b then mid else lo) (if b then hi else mid) (th b) a 1) =
                streamEval val (if b then hi else mid, lev) - streamEval val (if b then mid else lo, lev)) →
          (∑ b : Bool, ∑ d' ∈ Finset.range (D + 1),
              e b d' * val (SkeletonKey.velocity 0 rad lev (if b then mid else lo) (if b then hi else mid) (th b) a d'))
            = (parts.map (fun p => p.2 * val p.1)).sum
  | _, _ => False

structure MeshData (k N : ℕ) (Sp : CellSplit k N) where
  coords : Fin Sp.cellCount → CellCoords k Sp.slots
  ownerCell : Fin Sp.slots → Fin Sp.cellCount
  ownerRow : (i : Fin Sp.slots) →
    Fin (systemSkeletonCoords (coords (ownerCell i)).layout (coords (ownerCell i)).param).card
  classCount : ℕ
  nodeClass : Fin Sp.cellCount → Bool → Fin classCount
  classRoot : Fin classCount → Fin Sp.cellCount
  classRootSide : Fin classCount → Bool
  classRootDatum : (cl : Fin classCount) →
    Fin (coords (classRoot cl)).layout.presCount × Fin (coords (classRoot cl)).layout.degSide
  classPath : Fin classCount → List (Fin Sp.cellCount × Bool)
  delaySlot : Fin Sp.delayCount → Fin Sp.slots
  delayRow : Fin Sp.delayCount → List (Fin Sp.slots × ℝ)
  delayExpansion : Fin Sp.slots → List (Fin Sp.slots × ℝ)

namespace MeshData

variable {k N : ℕ} {Sp : CellSplit k N} (M : MeshData k N Sp)

def rowDatum (K : Fin Sp.cellCount) (j : Fin (systemSkeletonCoords (M.coords K).layout (M.coords K).param).card) :
    (M.coords K).layout.Datum × Fin 2 :=
  ((systemSkeletonCoords (M.coords K).layout (M.coords K).param).equivFin.symm j).1

def rootValue (x : FieldTuple k) (cl : Fin M.classCount) : ℝ :=
  -((M.coords (M.classRoot cl)).layout.pressureDatumValue x (M.classRootDatum cl)) /
    (if M.classRootSide cl then (M.coords (M.classRoot cl)).layout.shiftCoefRight (M.classRootDatum cl)
      else (M.coords (M.classRoot cl)).layout.shiftCoefLeft (M.classRootDatum cl))

def classValue (x : FieldTuple k) (cl : Fin M.classCount) : ℝ :=
  M.rootValue x cl
    + ((M.classPath cl).map (fun e => if e.2 then (M.coords e.1).layout.gaugeJump (M.coords e.1).gaugeSpec x
        else -(M.coords e.1).layout.gaugeJump (M.coords e.1).gaugeSpec x)).sum

def canonicalLeft (K : Fin Sp.cellCount) (x : FieldTuple k) : ℝ := M.classValue x (M.nodeClass K false)

def canonicalRight (K : Fin Sp.cellCount) (x : FieldTuple k) : ℝ := M.classValue x (M.nodeClass K true)

def localValue {N' : ℕ} (c : FracCellData k N') (K : Fin Sp.cellCount) (x : FieldTuple k)
    (j : Fin (systemSkeletonCoords (M.coords K).layout (M.coords K).param).card) : ℝ :=
  (M.coords K).layout.realPart
      ((M.coords K).layout.shiftedData ((M.coords K).layout.gaugeShiftOf (M.canonicalLeft K) (M.canonicalRight K)) x)
      (M.rowDatum K j)
    / presetScale (M.coords K).layout c.splitVisc (M.rowDatum K j).1

def ownerKey (i : Fin Sp.slots) : SkeletonKey :=
  keyOf (M.coords (M.ownerCell i)).layout (M.rowDatum (M.ownerCell i) (M.ownerRow i)).1

def rowKey (K : Fin Sp.cellCount) (j : Fin (systemSkeletonCoords (M.coords K).layout (M.coords K).param).card) :
    SkeletonKey :=
  keyOf (M.coords K).layout (M.rowDatum K j).1

def ownerNodes (i : Fin Sp.slots) : List (ℝ × Fin M.classCount) :=
  (pressurePositions (M.coords (M.ownerCell i)).layout (M.rowDatum (M.ownerCell i) (M.ownerRow i)).1).map
    (fun q => (q.1, M.nodeClass (M.ownerCell i) q.2))

def rowNodes (K : Fin Sp.cellCount) (j : Fin (systemSkeletonCoords (M.coords K).layout (M.coords K).param).card) :
    List (ℝ × Fin M.classCount) :=
  (pressurePositions (M.coords K).layout (M.rowDatum K j).1).map (fun q => (q.1, M.nodeClass K q.2))

def participantNodes (K : Fin Sp.cellCount) (j : Fin (systemSkeletonCoords (M.coords K).layout (M.coords K).param).card)
    (parts : List (Fin Sp.slots × ℝ)) : List (ℝ × Fin M.classCount) :=
  M.rowNodes K j ++ (parts.map (fun p => M.ownerNodes p.1)).flatten

def baseMoment {N' : ℕ} (c : FracCellData k N') (x : FieldTuple k) (i : Fin Sp.slots) : ℝ :=
  if h : ∃ a, Sp.kappaSlot a = i then x.2.2.2.1 h.choose else M.localValue c (M.ownerCell i) x (M.ownerRow i)

def IsDelaySlot (i : Fin Sp.slots) : Prop := ∃ j, M.delaySlot j = i

open Classical in
def canonicalMoment {N' : ℕ} (c : FracCellData k N') (x : FieldTuple k) (i : Fin Sp.slots) : ℝ :=
  if M.IsDelaySlot i then ((M.delayExpansion i).map (fun p => p.2 * M.baseMoment c x p.1)).sum
  else M.baseMoment c x i

open Classical in
def delayVector (j : Fin Sp.delayCount) : Fin Sp.slots ⊕ Fin k → ℝ :=
  Sum.elim (fun i => (if M.delaySlot j = i then 1 else 0) - rowEntries (M.delayRow j) i) (fun _ => 0)

def extraKeys (extra : List ((K' : Fin Sp.cellCount) × (M.coords K').layout.Datum × ℝ)) :
    List (SkeletonKey × ℝ) :=
  extra.map (fun e => (keyOf (M.coords e.1).layout e.2.1, e.2.2))

def extraNodes (extra : List ((K' : Fin Sp.cellCount) × (M.coords K').layout.Datum × ℝ)) :
    List (ℝ × Fin M.classCount) :=
  (extra.map (fun e => (pressurePositions (M.coords e.1).layout e.2.1).map
    (fun q => (q.1, M.nodeClass e.1 q.2)))).flatten

def DeletedKey (K : Fin Sp.cellCount) (j : Fin (systemSkeletonCoords (M.coords K).layout (M.coords K).param).card)
    (key : SkeletonKey) : Prop :=
  ∃ (K' : Fin Sp.cellCount) (d : (M.coords K').layout.Datum), (M.coords K').layout.IsGaugeDeleted d ∧
    keyOf (M.coords K').layout d = key ∧
    ∀ u ∈ M.rowNodes K j, ∀ v ∈ (pressurePositions (M.coords K').layout d).map (fun q => (q.1, M.nodeClass K' q.2)),
      u.1 = v.1 → u.2 = v.2

end MeshData

open Classical in
structure IsMeshData (α : ℝ) {k N : ℕ} (c : FracCellData k N) (Sp : CellSplit k N) (M : MeshData k N Sp) : Prop where
  gauge_specs : ∀ K, IsGaugeSpec (M.coords K).layout (M.coords K).gaugeSpec
  gauge_valid : ∀ K, IsFaceSegment (M.coords K).layout.gauge ∧ (M.coords K).layout.gauge.testCoef 0 0 ≠ 0 ∧
    0 ≤ (M.coords K).layout.gauge.lo ∧
    ((M.coords K).layout.gauge.radial = true → (M.coords K).layout.gauge.level ≠ 0 ∧
      0 ≤ min (M.coords K).layout.gauge.level (M.coords K).layout.gauge.other)
  gauge_canonical : ∀ K, (M.coords K).gaugeLeft = M.canonicalLeft K ∧ (M.coords K).gaugeRight = M.canonicalRight K
  kappa_injective : Function.Injective Sp.kappaSlot
  kappa_unowned : ∀ a K j, (M.coords K).Tmap j (Sp.kappaSlot a) = 0
  delay_injective : Function.Injective M.delaySlot
  delay_not_kappa : ∀ j a, M.delaySlot j ≠ Sp.kappaSlot a
  delay_unowned : ∀ j K r, (M.coords K).Tmap r (M.delaySlot j) = 0
  expansion_base : ∀ i, ∀ p ∈ M.delayExpansion i, ¬ M.IsDelaySlot p.1
  expansion_consistent : ∀ j l, ¬ M.IsDelaySlot l → rowEntries (M.delayExpansion (M.delaySlot j)) l =
    ((M.delayRow j).map (fun p => p.2 *
      (if M.IsDelaySlot p.1 then rowEntries (M.delayExpansion p.1) l else if p.1 = l then 1 else 0))).sum
  delay_free : ∀ j i, Sp.freeMap (M.delaySlot j) i = ((M.delayRow j).map (fun p => p.2 * Sp.freeMap p.1 i)).sum
  delay_form : ∀ j, Sp.delayForm j = Matrix.vecMulVec (M.delayVector j) (M.delayVector j)
  rows : ∀ K j, ∃ (parts : List (Fin Sp.slots × ℝ))
      (extra : List ((K' : Fin Sp.cellCount) × (M.coords K').layout.Datum × ℝ)),
    (∀ i', (M.coords K).Tmap j i' = rowEntries parts i') ∧
    (∀ p ∈ parts, ∀ a, Sp.kappaSlot a ≠ p.1) ∧
    (∀ p ∈ parts, ¬ M.IsDelaySlot p.1) ∧
    (∀ p ∈ parts, (M.rowDatum (M.ownerCell p.1) (M.ownerRow p.1)).2 = (M.rowDatum K j).2) ∧
    (∀ e ∈ extra, (M.coords e.1).layout.IsGaugeDeleted e.2.1) ∧
    ((extra = [] ∧ ∃ i, parts = [(i, 1)] ∧ M.rowKey K j = M.ownerKey i ∧
        (M.rowKey K j = SkeletonKey.private_ → M.ownerCell i = K ∧ HEq (M.ownerRow i) j)) ∨
      SegmentSplit (M.rowKey K j) (parts.map (fun p => (M.ownerKey p.1, p.2)) ++ M.extraKeys extra) ∨
      FluxSplit (M.rowKey K j) (parts.map (fun p => (M.ownerKey p.1, p.2)) ++ M.extraKeys extra) ∨
      (parts = [] ∧ extra = [] ∧ M.DeletedKey K j (M.rowKey K j))) ∧
    (∀ u ∈ M.participantNodes K j parts ++ M.extraNodes extra,
      ∀ v ∈ M.participantNodes K j parts ++ M.extraNodes extra, u.1 = v.1 → u.2 = v.2)
  owner_row : ∀ i, (∀ a, Sp.kappaSlot a ≠ i) → ¬ M.IsDelaySlot i →
    ∀ i', (M.coords (M.ownerCell i)).Tmap (M.ownerRow i) i' = if i' = i then 1 else 0
  same_order : ∀ K, (M.coords K).layout.order = c.order
  same_gauge : ∀ K K', (M.coords K).layout.gauge = (M.coords K').layout.gauge
  radial_segments : ∀ K s, ((M.coords K).layout.segment s).radial →
    ((M.coords K).layout.segment s).level ≠ 0 ∧
      0 ≤ min ((M.coords K).layout.segment s).level ((M.coords K).layout.segment s).other
  radial_pressure_segments : ∀ K s, ((M.coords K).layout.presSegment s).radial →
    ((M.coords K).layout.presSegment s).level ≠ 0 ∧
      0 ≤ min ((M.coords K).layout.presSegment s).level ((M.coords K).layout.presSegment s).other
  corners_valid : ∀ K cr, ((M.coords K).layout.corner cr).1 ≠ 0 ∧
    ((M.coords K).layout.cornerOther cr).1 ≠ ((M.coords K).layout.corner cr).1 ∧
    ((M.coords K).layout.cornerOther cr).2 ≠ ((M.coords K).layout.corner cr).2 ∧
    0 ≤ min ((M.coords K).layout.corner cr).1 ((M.coords K).layout.cornerOther cr).1
  segments_valid : ∀ K, (∀ s, IsFaceSegment ((M.coords K).layout.segment s)) ∧
    ∀ s, IsFaceSegment ((M.coords K).layout.presSegment s)
  segments_nonneg : ∀ K, (∀ s, 0 ≤ ((M.coords K).layout.segment s).lo) ∧
    ∀ s, 0 ≤ ((M.coords K).layout.presSegment s).lo
  root_cells : ∀ cl, (M.classPath cl = [] ↔ M.nodeClass (M.classRoot cl) (M.classRootSide cl) = cl) ∧
    M.classRootDatum cl ∈ (M.coords (M.classRoot cl)).gaugeSpec.roots ∧
    (M.classRootSide cl = true →
      (M.coords (M.classRoot cl)).layout.shiftCoefRight (M.classRootDatum cl) ≠ 0 ∧
        (M.coords (M.classRoot cl)).layout.shiftCoefLeft (M.classRootDatum cl) = 0) ∧
    (M.classRootSide cl = false →
      (M.coords (M.classRoot cl)).layout.shiftCoefLeft (M.classRootDatum cl) ≠ 0 ∧
        (M.coords (M.classRoot cl)).layout.shiftCoefRight (M.classRootDatum cl) = 0)
  roots_exact : ∀ K r, r ∈ (M.coords K).gaugeSpec.roots →
    ∃ cl, ∃ _ : M.classRoot cl = K, HEq (M.classRootDatum cl) r ∧ M.classPath cl = []
  path_edges : ∀ K e, (M.coords K).gaugeSpec.edge = some e →
      (M.classRoot (M.nodeClass K true) = M.classRoot (M.nodeClass K false) ∧
        M.classRootSide (M.nodeClass K true) = M.classRootSide (M.nodeClass K false) ∧
        HEq (M.classRootDatum (M.nodeClass K true)) (M.classRootDatum (M.nodeClass K false))) ∧
      (M.classPath (M.nodeClass K true) = M.classPath (M.nodeClass K false) ++ [(K, true)] ∨
        M.classPath (M.nodeClass K false) = M.classPath (M.nodeClass K true) ++ [(K, false)])
  axis_left : ∀ K K', (M.coords K).layout.box.r₁ = 0 → (M.coords K').layout.box.r₁ = 0 →
    M.nodeClass K false = M.nodeClass K' false

end CellCoordinates

end CellCert

end Breakdown

end
end

section

open scoped ContDiff

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace GivenFields

open SteadyCert

structure ChartParams where
  L0 : ℝ
  rc : ℝ
  eps : ℝ
  m : ℕ

structure IsChartParams (P : ChartParams) : Prop where
  L0_pos : 0 < P.L0
  rc_pos : 0 < P.rc
  eps_pos : 0 < P.eps
  eps_lt : P.eps < 1 / 8
  m_pos : 0 < P.m

def heightRatio (y : Space) : ℝ := y 2 / ‖y‖

def qOf (y : Space) : ℝ := 1 - heightRatio y ^ 2

def angleOf (y : Space) : ℝ := Complex.arg (⟨y 0, y 1⟩ : ℂ)

def chartT (P : ChartParams) (y : Space) : ℝ := ‖y‖ / (‖y‖ + P.L0)

def chartS (P : ChartParams) (y : Space) : ℝ := 1 - chartT P y

def coreRatioT (P : ChartParams) (t : ℝ) : ℝ :=
  P.L0 ^ 2 * t ^ 2 / (P.L0 ^ 2 * t ^ 2 + P.rc ^ 2 * (1 - t) ^ 2)

def logPhase (P : ChartParams) (y : Space) : ℝ := (1 / 2) * Real.log (1 + ‖y‖ ^ 2 / P.rc ^ 2)

def decayFactor (P : ChartParams) (y : Space) : ℝ := chartS P y ^ (2 * P.eps)

def radialVec (y : Space) (i : Fin 3) : ℝ := y i / ‖y‖

def polarVecQ (y : Space) (i : Fin 3) : ℝ :=
  ![heightRatio y * y 0 / ‖y‖, heightRatio y * y 1 / ‖y‖, -(qOf y)] i

def azimVecQ (y : Space) (i : Fin 3) : ℝ := ![-(y 1) / ‖y‖, y 0 / ‖y‖, 0] i

def ofComponents (w : Fin 3 → ℝ) : Space :=
  EuclideanSpace.single 0 (w 0) + EuclideanSpace.single 1 (w 1) + EuclideanSpace.single 2 (w 2)

structure TensorMesh where
  tBreaks : List ℝ
  xBreaks : List ℝ

structure IsTensorMesh (M : TensorMesh) : Prop where
  t_sorted : M.tBreaks.Pairwise (· < ·)
  x_sorted : M.xBreaks.Pairwise (· < ·)
  t_first : M.tBreaks.head? = some 0
  t_last : M.tBreaks.getLast? = some 1
  x_first : M.xBreaks.head? = some 0
  x_last : M.xBreaks.getLast? = some 1

def cellIndex (l : List ℝ) (u : ℝ) : ℕ := ((l.drop 1).dropLast.filter (fun b => decide (b ≤ u))).length

def cellCount (l : List ℝ) : ℕ := l.length - 1

structure Spline where
  mesh : TensorMesh
  piece : ℕ → ℕ → MvPolynomial (Fin 2) ℂ

def Spline.evalHalf (S : Spline) (t x : ℝ) : ℂ :=
  MvPolynomial.eval ![(t : ℂ), (x : ℂ)] (S.piece (cellIndex S.mesh.tBreaks t) (cellIndex S.mesh.xBreaks x))

def Spline.eval (S : Spline) (odd : Bool) (t x : ℝ) : ℂ :=
  (if odd && decide (x < 0) then -1 else 1) * S.evalHalf t |x|

def atFirst (c : ℂ) (P : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.bind₁ (fun k => if k = 0 then MvPolynomial.C c else MvPolynomial.X 1) P

def atSecond (c : ℂ) (P : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.bind₁ (fun k => if k = 1 then MvPolynomial.C c else MvPolynomial.X 0) P

def tDeriv (o : ℕ) (P : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ := (MvPolynomial.pderiv 0)^[o] P

def xDeriv (o : ℕ) (P : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ := (MvPolynomial.pderiv 1)^[o] P

structure IsSplineClass (a b : ℕ) (odd : Bool) (S : Spline) : Prop where
  mesh : IsTensorMesh S.mesh
  t_joins : ∀ i, 1 ≤ i → i < cellCount S.mesh.tBreaks → ∀ j < cellCount S.mesh.xBreaks, ∀ o ≤ a,
    atFirst (S.mesh.tBreaks.getD i 0 : ℂ) (tDeriv o (S.piece (i - 1) j)) =
      atFirst (S.mesh.tBreaks.getD i 0 : ℂ) (tDeriv o (S.piece i j))
  x_joins : ∀ j, 1 ≤ j → j < cellCount S.mesh.xBreaks → ∀ i < cellCount S.mesh.tBreaks, ∀ o ≤ b,
    atSecond (S.mesh.xBreaks.getD j 0 : ℂ) (xDeriv o (S.piece i (j - 1))) =
      atSecond (S.mesh.xBreaks.getD j 0 : ℂ) (xDeriv o (S.piece i j))
  parity : ∀ i < cellCount S.mesh.tBreaks, ∀ o ≤ b, (Even o ↔ odd = true) →
    atSecond 0 (xDeriv o (S.piece i 0)) = 0

def Spline.IsReal (S : Spline) : Prop := ∀ i j (μ : Fin 2 →₀ ℕ), (MvPolynomial.coeff μ (S.piece i j)).im = 0

def Spline.conj (S : Spline) : Spline :=
  ⟨S.mesh, fun i j => MvPolynomial.map (starRingEnd ℂ) (S.piece i j)⟩

def Spline.VanishesFrom (S : Spline) (tb : ℝ) : Prop :=
  ∀ i j, tb ≤ S.mesh.tBreaks.getD i 1 → S.piece i j = 0

structure ModeAmp where
  radialAmp : Spline
  polarAmp : Spline
  streamAmp : Spline
  swirlAmp : Spline

def ModeAmp.conj (A : ModeAmp) : ModeAmp :=
  ⟨A.radialAmp.conj, A.polarAmp.conj, A.streamAmp.conj, A.swirlAmp.conj⟩

structure FieldData where
  modes : Finset ℤ
  amp : ℤ → ModeAmp
  lowOrder : ℤ → ℕ
  highOrder : ℕ
  axisOrder : ℤ → ℕ
  guardStream : ℝ
  guardSwirl : ℝ

def weightPoly (e0 e1 : ℕ) (t : ℝ) : ℂ := ((t ^ e0 * (1 - t) ^ e1 : ℝ) : ℂ)

def radialScale (f : ℝ → ℝ → ℂ) (t x : ℝ) : ℂ := ((t * (1 - t) : ℝ) : ℂ) * deriv (fun t' => f t' x) t

def twistedScale (P : ChartParams) (n : ℤ) (β : ℝ) (f : ℝ → ℝ → ℂ) (t x : ℝ) : ℂ :=
  radialScale f t x + (Complex.I * ((n : ℝ) * β * coreRatioT P t : ℝ) - ((2 * P.eps * t : ℝ) : ℂ)) * f t x

def heightDeriv (f : ℝ → ℝ → ℂ) (t x : ℝ) : ℂ := deriv (fun x' => f t x') x

def reducedField (P : ChartParams) (D : FieldData) (n : ℤ) (β : ℝ) (t x : ℝ) : Fin 3 → ℂ :=
  if n = 0 then
    let p := fun t' : ℝ => weightPoly 1 D.highOrder t'
    let Ψ := (D.amp 0).streamAmp.eval true
    let G := (D.amp 0).swirlAmp.eval false
    ![-(p t * heightDeriv (fun t' x' => ((1 - x' ^ 2 : ℝ) : ℂ) * Ψ t' x') t x),
      -(twistedScale P 0 β (fun t' x' => p t' * Ψ t' x') t x + 2 * (p t * Ψ t x)),
      p t * G t x]
  else
    let p := fun t' : ℝ => weightPoly (D.lowOrder n) D.highOrder t'
    let ur := fun t' x' => p t' * ((1 - x' ^ 2 : ℝ) : ℂ) ^ D.axisOrder n * (D.amp n).radialAmp.eval false t' x'
    let uθ := fun t' x' => p t' * ((1 - x' ^ 2 : ℝ) : ℂ) ^ D.axisOrder n * (D.amp n).polarAmp.eval true t' x'
    ![ur t x, uθ t x,
      (Complex.I / ((n * P.m : ℤ) : ℂ)) *
        (twistedScale P n β ur t x + 2 * ur t x - heightDeriv (fun t' x' => ((1 - x' ^ 2 : ℝ) : ℂ) * uθ t' x') t x)]

def modePhase (P : ChartParams) (n : ℤ) (β : ℝ) (y : Space) : ℂ :=
  Complex.exp (Complex.I * (((n * P.m : ℤ) : ℝ) * angleOf y + n * β * logPhase P y : ℝ))

def fieldOf (P : ChartParams) (D : FieldData) (β : ℝ) (y : Space) : Space :=
  ofComponents (fun i => ((decayFactor P y : ℂ) * ∑ n ∈ D.modes, modePhase P n β y *
    (reducedField P D n β (chartT P y) (heightRatio y) 0 * radialVec y i +
      reducedField P D n β (chartT P y) (heightRatio y) 1 * polarVecQ y i +
      reducedField P D n β (chartT P y) (heightRatio y) 2 * azimVecQ y i)).re)

structure IsFieldData (P : ChartParams) (e : ℕ) (D : FieldData) : Prop where
  modes_symm : ∀ n, n ∈ D.modes ↔ -n ∈ D.modes
  amp_conj : ∀ n ∈ D.modes, D.amp (-n) = (D.amp n).conj
  waveRadial : ∀ n ∈ D.modes, n ≠ 0 → IsSplineClass 2 1 false (D.amp n).radialAmp
  wavePolar : ∀ n ∈ D.modes, n ≠ 0 → IsSplineClass 1 2 true (D.amp n).polarAmp
  meanStream : 0 ∈ D.modes → IsSplineClass 2 2 true (D.amp 0).streamAmp ∧ (D.amp 0).streamAmp.IsReal
  meanSwirl : 0 ∈ D.modes → IsSplineClass 1 1 false (D.amp 0).swirlAmp ∧ (D.amp 0).swirlAmp.IsReal
  guard_stream : 0 ∈ D.modes → ∀ j < cellCount (D.amp 0).streamAmp.mesh.xBreaks,
    atFirst 0 ((D.amp 0).streamAmp.piece 0 j) = MvPolynomial.C (D.guardStream : ℂ) * MvPolynomial.X 1
  guard_swirl : 0 ∈ D.modes → ∀ j < cellCount (D.amp 0).swirlAmp.mesh.xBreaks,
    atFirst 0 ((D.amp 0).swirlAmp.piece 0 j) = MvPolynomial.C (D.guardSwirl : ℂ)
  lowOrder_ge : ∀ n ∈ D.modes, n ≠ 0 → 2 ≤ D.lowOrder n
  axisOrder_ge : ∀ n ∈ D.modes, n ≠ 0 → 2 ≤ D.axisOrder n
  orders_conj : ∀ n ∈ D.modes, D.lowOrder (-n) = D.lowOrder n ∧ D.axisOrder (-n) = D.axisOrder n
  highOrder_eq : D.highOrder = e

structure IsCompactFieldData (P : ChartParams) (e : ℕ) (tb : ℝ) (D : FieldData) : Prop where
  field : IsFieldData P e D
  one_le : 1 ≤ e
  tb_lt : tb < 1
  vanish : ∀ n ∈ D.modes, (D.amp n).radialAmp.VanishesFrom tb ∧ (D.amp n).polarAmp.VanishesFrom tb ∧
    (D.amp n).streamAmp.VanishesFrom tb ∧ (D.amp n).swirlAmp.VanishesFrom tb
  tb_break : ∀ n ∈ D.modes, tb ∈ (D.amp n).radialAmp.mesh.tBreaks ∧ tb ∈ (D.amp n).polarAmp.mesh.tBreaks ∧
    tb ∈ (D.amp n).streamAmp.mesh.tBreaks ∧ tb ∈ (D.amp n).swirlAmp.mesh.tBreaks

end GivenFields

end CellCert

end Breakdown

end
end

section

open scoped ContDiff

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace GivenFields

open SteadyCert

structure ProfileData (k : ℕ) where
  chart : ChartParams
  power : ℝ
  baseRate : ℝ
  rateSlope : Fin k → ℝ
  radius : Fin k → ℝ
  index : Finset (Fin k → ℕ)
  part : (Fin k → ℕ) → FieldData
  multCoef : (Fin k → ℕ) → Fin k → ℝ

namespace ProfileData

variable {k : ℕ} (D : ProfileData k)

def rate (p : Fin k → ℝ) : ℝ := D.baseRate + ∑ j, D.rateSlope j * p j

def phase (p : Fin k → ℝ) : ℝ := -(2 * D.power * (D.chart.m : ℝ) * D.rate p)

def monomialOf (p : Fin k → ℝ) (μ : Fin k → ℕ) : ℝ := ∏ j, p j ^ μ j

def profile (p : Fin k → ℝ) (y : Space) : Space :=
  ∑ μ ∈ D.index, monomialOf p μ • fieldOf D.chart (D.part μ) (D.phase p) y

def multiplier (p : Fin k → ℝ) (j : Fin k) : ℝ :=
  ∑ μ ∈ D.index, monomialOf p μ * D.multCoef μ j

def second (p : Fin k → ℝ) (y : Space) : Space →L[ℝ] Space →L[ℝ] Space :=
  fderiv ℝ (fderiv ℝ (D.profile p)) y

open Classical in
def powerField (p : Fin k → ℝ) : Space → Space :=
  if h : ∃ P, IsWeakFractionalPower D.power (D.profile p) P then h.choose else fun _ => 0

end ProfileData

structure IsProfileData {k : ℕ} (D : ProfileData k) : Prop where
  chart : IsChartParams D.chart
  power_eq : D.power = 1 + D.chart.eps
  radius_nonneg : ∀ j, 0 ≤ D.radius j
  index_zero : (0 : Fin k → ℕ) ∈ D.index
  index_down : ∀ μ ∈ D.index, ∀ ν : Fin k → ℕ, ν ≤ μ → ν ∈ D.index
  parts : ∀ μ ∈ D.index, IsFieldData D.chart 1 (D.part μ)

structure IsProfileInstance {k N : ℕ} (D : ProfileData k) (d : FracCertData k N) : Prop where
  profile_eq : d.profile = D.profile
  second_eq : d.profileSecond = D.second
  power_eq : d.profilePower = D.powerField
  rate_eq : d.rotationRate = D.rate
  radius_eq : d.radius = D.radius
  order_eq : d.order = D.chart.m
  multiplier_eq : d.multiplier = D.multiplier

structure IsCentreInstance {k N : ℕ} (D : ProfileData k) (c : FracCellData k N) : Prop where
  centre_eq : c.centre = D.profile 0
  centreSecond_eq : c.centreSecond = D.second 0
  order_eq : c.order = D.chart.m

end GivenFields

end CellCert

end Breakdown

end
end

section

open MeasureTheory

open scoped ContDiff

noncomputable section

namespace Breakdown

namespace CellCert

namespace Reduction

open SteadyCert

def horizontalNorm (y : Space) : ℝ := Real.sqrt (y 0 ^ 2 + y 1 ^ 2)

def kernelShell (μ M d : ℝ) : ℝ :=
  if 0 < d then min (μ / (4 * Real.pi * d)) ((M / 2) * ((d ^ 3 + 3 * μ / (4 * Real.pi * M)) ^ ((2 : ℝ) / 3) - d ^ 2))
  else (M / 2) * (3 * μ / (4 * Real.pi * M)) ^ ((2 : ℝ) / 3)

def gapDist (aLo : ℝ) (aHi : Option ℝ) (bLo : ℝ) (bHi : Option ℝ) : ℝ :=
  max 0 (max (match bHi with | some h => aLo - h | none => 0) (match aHi with | some h => bLo - h | none => 0))

def sheetArea (l D : ℝ) : ℝ := Real.pi * (D ^ 2 * Real.arsinh (l / D) + l * Real.sqrt (D ^ 2 + l ^ 2))

structure CellSumData where
  pieceCount : ℕ
  pieceRhoLo : Fin pieceCount → ℝ
  pieceRhoHi : Fin pieceCount → Option ℝ
  pieceZLo : Fin pieceCount → ℝ
  pieceZHi : Fin pieceCount → Option ℝ
  pieceSolid : Fin pieceCount → Set Space
  pieceSup : Fin pieceCount → ℝ
  pieceMass : Fin pieceCount → ℝ
  boxCount : ℕ
  boxRhoLo : Fin boxCount → ℝ
  boxRhoHi : Fin boxCount → Option ℝ
  boxZLo : Fin boxCount → ℝ
  boxZHi : Fin boxCount → Option ℝ
  rule : Fin boxCount → Fin pieceCount → Bool → Fin 3
  sectorLength : Fin boxCount → Fin pieceCount → Bool → ℝ
  boxBound : Fin boxCount → ℝ

namespace CellSumData

variable (D : CellSumData) (m : ℕ)

def sectorDist (a : Fin D.boxCount) (b : Fin D.pieceCount) (mirrored : Bool) (i : ℕ) : ℝ :=
  Real.sqrt (gapDist (D.boxRhoLo a) (D.boxRhoHi a) (D.pieceRhoLo b) (D.pieceRhoHi b) ^ 2
    + (if mirrored then D.boxZLo a + D.pieceZLo b
        else gapDist (D.boxZLo a) (D.boxZHi a) (D.pieceZLo b) (D.pieceZHi b)) ^ 2
    + 4 * D.boxRhoLo a * D.pieceRhoLo b * Real.sin (Real.pi * i / m) ^ 2)

def sectorSum (a : Fin D.boxCount) (b : Fin D.pieceCount) (mirrored : Bool) (first : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico first (m / 2), 2 * kernelShell (D.pieceMass b / m) (D.pieceSup b) (D.sectorDist m a b mirrored i)

def sectorConst (a : Fin D.boxCount) (b : Fin D.pieceCount) : ℝ :=
  Real.sqrt (D.boxRhoLo a * D.pieceRhoLo b) * Real.sin (Real.pi / m) / (Real.pi / m)

def nearTerm (a : Fin D.boxCount) (b : Fin D.pieceCount) (mirrored : Bool) : ℝ :=
  let d₀ := D.sectorDist m a b mirrored 0
  let l := D.sectorLength a b mirrored
  let D₁ := Real.sqrt (d₀ ^ 2 + ((D.pieceRhoHi b).getD 0 - D.pieceRhoLo b) * ((D.pieceZHi b).getD 0 - D.pieceZLo b) / Real.pi)
  2 * (D.pieceMass b / m) / (4 * Real.pi * Real.sqrt (d₀ ^ 2 + l ^ 2))
    + D.pieceSup b * (D.pieceRhoHi b).getD 0 * (sheetArea l D₁ - sheetArea l d₀) / (2 * Real.pi * D.sectorConst m a b)

def pairTerm (a : Fin D.boxCount) (b : Fin D.pieceCount) (mirrored : Bool) : ℝ :=
  match D.rule a b mirrored with
  | 0 => D.sectorSum m a b mirrored 0
  | 1 => kernelShell (D.pieceMass b) (D.pieceSup b) (D.sectorDist m a b mirrored 0)
  | _ => D.nearTerm m a b mirrored + D.sectorSum m a b mirrored 1

end CellSumData

end Reduction

end CellCert

end Breakdown

end
end

section

open MeasureTheory

open scoped ContDiff

noncomputable section

namespace Breakdown

namespace CellCert

namespace Reduction

open SteadyCert

def IsWeakNegTraceOf (X L : Space → Space) : Prop :=
  ∀ φ : Space → Space, IsTestVectorField φ →
    ∫ y, inner ℝ (X y) (-sumSecondPartialsAt φ y) = ∫ y, inner ℝ (L y) (φ y)

def IsWeakMatrixDivergenceOf (Y : Space → (Space →L[ℝ] Space)) (D : Space → Space) : Prop :=
  ∀ φ : Space → Space, IsTestVectorField φ →
    ∫ y, entryInner (fderiv ℝ φ y) (Y y) = -∫ y, inner ℝ (D y) (φ y)

def lowPowerNormalizer (ε : ℝ) : ℝ :=
  ∫ z : Space, ‖z‖ ^ (-(3 + 2 * ε)) * (1 - Real.cos (z 0))

def lowPowerAt (ε : ℝ) (f : Space → Space) (x : Space) : Space :=
  (lowPowerNormalizer ε)⁻¹ • ∫ z : Space, ‖z‖ ^ (-(3 + 2 * ε)) • ((1 / 2 : ℝ) • ((2 : ℝ) • f x - f (x + z) - f (x - z)))

def ringPoint (ρ θ z : ℝ) : Space :=
  EuclideanSpace.single 0 (ρ * Real.cos θ) + EuclideanSpace.single 1 (ρ * Real.sin θ) + EuclideanSpace.single 2 z

def horizontalPart (F : Space → Space) (y : Space) : ℂ := (F y 0 : ℂ) + Complex.I * (F y 1 : ℂ)

def verticalPart (F : Space → Space) (y : Space) : ℂ := (F y 2 : ℂ)

def angularMode (u : Space → ℂ) (k : ℤ) (ρ z : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ θ in (-Real.pi)..Real.pi, Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)) * u (ringPoint ρ θ z)

def harmonicWeightSqOn (modes : Finset ℤ) (F : Space → Space) : ENNReal :=
  ∑ k ∈ modes, ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ),
    ENNReal.ofReal (2 * Real.pi * q.1 * (q.1 ^ 2 + q.2 ^ 2) *
      (‖angularMode (horizontalPart F) k q.1 q.2‖ ^ 2 / (((|k| : ℤ) : ℝ) + 1 / 2) ^ 2
        + ‖angularMode (verticalPart F) k q.1 q.2‖ ^ 2 / (((|k| : ℤ) : ℝ) + 3 / 2) ^ 2))

def driftAdjointField (α a : ℝ) (ζ : Space → Space) (Dζ : Space → (Space →L[ℝ] Space)) (y : Space) : Space :=
  (1 - 4 * (1 / (2 * α))) • ζ y - (1 / (2 * α)) • Dζ y y - a • (Dζ y (axialTurn y) - axialTurn (ζ y))

def convectionAdjointField (W : Space → Space) (DW : Space → (Space →L[ℝ] Space)) (ζ : Space → Space)
    (Dζ : Space → (Space →L[ℝ] Space)) (y : Space) : Space :=
  -crossVec (curlOf (Dζ y)) (W y) + (2 : ℝ) • ContinuousLinearMap.adjoint (DW y) (ζ y)

structure AdjointDual (k : ℕ) where
  adjointGrad : Space → (Space →L[ℝ] Space)
  adjointSecond : Space → (Space →L[ℝ] Space →L[ℝ] Space)
  sharpTrace : Space → Space
  sharpGrad : Space → (Space →L[ℝ] Space)
  pinPotential : Fin k → Space → Space
  pinSecond : Fin k → Space → (Space →L[ℝ] Space →L[ℝ] Space)
  pinTrace : Fin k → Space → Space
  pinScale : Fin k → ℝ
  pressure : Space → ℝ
  pressureGrad : Space → Space
  dualField : Space → Space
  dualGrad : Space → (Space →L[ℝ] Space)
  dualTrace : Space → Space
  potentialField : Space → Space
  potentialGrad : Space → (Space →L[ℝ] Space)
  potentialTrace : Space → Space
  potentialScale : ℝ
  fluxField : Space → (Space →L[ℝ] Space)
  fluxDiv : Space → Space
  inverseSquarePart : Space → Space
  exactSet : Finset (Fin k)
  shiftField : Fin k → Space → Space
  shiftGrad : Fin k → Space → (Space →L[ℝ] Space)
  dualBound : ℝ
  potentialBound : ℝ
  fluxBound : ℝ
  inverseSquareBound : ℝ
  inverseSquareModes : Finset ℤ
  shiftBound : Fin k → ℝ
  shiftGradBound : Fin k → ℝ

namespace AdjointDual

variable {k : ℕ} (D : AdjointDual k)

def pinDual (l : Fin k) (y : Space) : Space := (1 / D.pinScale l) • D.pinTrace l y

def residualField (α : ℝ) {N : ℕ} (d : FracCertData k N) (j : Fin k) (p : Fin k → ℝ) (y : Space) : Space :=
  driftAdjointField α (d.rotationRate p) (d.adjoint j p) D.adjointGrad y + D.sharpTrace y
    + convectionAdjointField (d.profile p) (d.gradProfile p) (d.adjoint j p) D.adjointGrad y
    - ∑ l, d.adjointPin j p l • D.pinDual l y + D.pressureGrad y

def remainderField (α : ℝ) {N : ℕ} (d : FracCertData k N) (j : Fin k) (p : Fin k → ℝ) (y : Space) : Space :=
  D.residualField α d j p y - D.dualTrace y - D.potentialScale • D.potentialTrace y - D.fluxDiv y

end AdjointDual

end Reduction

end CellCert

end Breakdown

end
end

section

open scoped ContDiff ENNReal

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace GivenFields

open SteadyCert

def multiPow {k : ℕ} (γ : Fin k → ℕ) (p : Fin k → ℝ) : ℝ := ∏ j, p j ^ γ j

structure FieldFamily (k : ℕ) where
  indices : Finset (Fin k → ℕ)
  coef : (Fin k → ℕ) → FieldData

def FieldFamily.eval {k : ℕ} (P : ChartParams) (F : FieldFamily k) (phase : (Fin k → ℝ) → ℝ)
    (p : Fin k → ℝ) (y : Space) : Space :=
  ∑ γ ∈ F.indices, multiPow γ p • fieldOf P (F.coef γ) (phase p) y

def IsDownClosed {k : ℕ} (S : Finset (Fin k → ℕ)) : Prop :=
  ∀ γ ∈ S, ∀ γ' : Fin k → ℕ, γ' ≤ γ → γ' ∈ S

structure PressureData where
  modes : Finset ℤ
  firstAmp : ℤ → Spline
  secondAmp : ℤ → Spline
  firstLow : ℤ → ℕ
  firstHigh : ℕ
  secondLow : ℤ → ℕ
  secondHigh : ℕ
  axisOrder : ℤ → ℕ

def pressureShape (P : ChartParams) (low high axis : ℕ) (S : Spline) (y : Space) : ℂ :=
  ((chartT P y ^ low * chartS P y ^ high * qOf y ^ axis : ℝ) : ℂ) * S.eval false (chartT P y) (heightRatio y)

def pressureOf (P : ChartParams) (D : PressureData) (β : ℝ) (y : Space) : ℝ :=
  (∑ n ∈ D.modes, (((decayFactor P y : ℝ) : ℂ) * modePhase P n β y * pressureShape P (D.firstLow n) D.firstHigh (D.axisOrder n) (D.firstAmp n) y
    + ((decayFactor P y ^ 2 : ℝ) : ℂ) * modePhase P n β y * pressureShape P (D.secondLow n) D.secondHigh (D.axisOrder n) (D.secondAmp n) y)).re

structure IsPressureData (P : ChartParams) (D : PressureData) : Prop where
  amp_class : ∀ n ∈ D.modes, IsSplineClass 0 0 false (D.firstAmp n) ∧ IsSplineClass 0 0 false (D.secondAmp n)
  conj_closed : ∀ n ∈ D.modes, -n ∈ D.modes
  conj_data : ∀ n ∈ D.modes, D.firstAmp (-n) = (D.firstAmp n).conj ∧ D.secondAmp (-n) = (D.secondAmp n).conj
  high_ge : 2 ≤ D.firstHigh ∧ 2 ≤ D.secondHigh
  low_axis_ge : ∀ n ∈ D.modes, n ≠ 0 → 1 ≤ D.axisOrder n
  orders_conj : ∀ n ∈ D.modes, D.firstLow (-n) = D.firstLow n ∧ D.secondLow (-n) = D.secondLow n ∧
    D.axisOrder (-n) = D.axisOrder n

structure AtomData where
  harmonics : Finset ℕ
  plusAmp : ℕ → Spline
  minusAmp : ℕ → Spline
  heightAmp : ℕ → Spline

def atomLastT (S : Spline) : ℕ := cellCount S.mesh.tBreaks - 1

def atomLastX (S : Spline) : ℕ := cellCount S.mesh.xBreaks - 1

structure IsAtomSpline (odd : Bool) (S : Spline) (harmonic : ℕ) : Prop where
  spline : IsSplineClass 1 1 odd S
  at_origin : ∀ j < cellCount S.mesh.xBreaks, atFirst 0 (S.piece 0 j) = 0
  at_infinity : ∀ j < cellCount S.mesh.xBreaks, atFirst 1 (S.piece (atomLastT S) j) = 0 ∧
    atFirst 1 (tDeriv 1 (S.piece (atomLastT S) j)) = 0
  at_axis : harmonic ≠ 0 → ∀ i < cellCount S.mesh.tBreaks, atSecond 1 (S.piece i (atomLastX S)) = 0

def atomTerm (P : ChartParams) (j : ℕ) (a : ℕ) (M : ℤ) (β : ℝ) (S : Spline) (y : Space) : ℂ :=
  Complex.exp (Complex.I * ((j : ℝ) * β * logPhase P y + (M : ℝ) * angleOf y : ℝ)) *
    ((Real.sqrt (qOf y) ^ a : ℝ) : ℂ) * S.eval (decide (a = 0)) (chartT P y) (heightRatio y)

def atomPlane (P : ChartParams) (X : AtomData) (β : ℝ) (y : Space) : ℂ :=
  ((decayFactor P y : ℝ) : ℂ) *
    ((∑ j ∈ X.harmonics, atomTerm P j 1 ((j : ℤ) * P.m + 1) β (X.plusAmp j) y) +
      ∑ j ∈ X.harmonics.filter (fun j => 1 ≤ j),
        (starRingEnd ℂ) (atomTerm P j 1 ((j : ℤ) * P.m - 1) β (X.minusAmp j) y))

def atomHeight (P : ChartParams) (X : AtomData) (β : ℝ) (y : Space) : ℂ :=
  ((decayFactor P y : ℝ) : ℂ) *
    ∑ j ∈ X.harmonics, ((if j = 0 then 1 else 2 : ℝ) : ℂ) * atomTerm P j 0 ((j : ℤ) * P.m) β (X.heightAmp j) y

def atomOf (P : ChartParams) (X : AtomData) (β : ℝ) (y : Space) : Space :=
  ofComponents ![(atomPlane P X β y).re, (atomPlane P X β y).im, (atomHeight P X β y).re]

structure IsAtomData (P : ChartParams) (X : AtomData) : Prop where
  plus_shape : ∀ j ∈ X.harmonics, IsAtomSpline false (X.plusAmp j) j
  minus_shape : ∀ j ∈ X.harmonics, 1 ≤ j → IsAtomSpline false (X.minusAmp j) j
  height_shape : ∀ j ∈ X.harmonics, IsAtomSpline true (X.heightAmp j) j
  height_zero_real : 0 ∈ X.harmonics → (X.heightAmp 0).IsReal

structure IsRadialContinuous (S : Spline) : Prop where
  mesh : IsTensorMesh S.mesh
  t_joins : ∀ i, 1 ≤ i → i < cellCount S.mesh.tBreaks → ∀ j < cellCount S.mesh.xBreaks,
    atFirst (S.mesh.tBreaks.getD i 0 : ℂ) (S.piece (i - 1) j) = atFirst (S.mesh.tBreaks.getD i 0 : ℂ) (S.piece i j)

structure IsFluxSpline (S : Spline) : Prop where
  continuous : IsRadialContinuous S
  at_infinity : ∀ j < cellCount S.mesh.xBreaks, atFirst 1 (S.piece (atomLastT S) j) = 0 ∧
    atFirst 1 (tDeriv 1 (S.piece (atomLastT S) j)) = 0

def FluxData := AtomData

def fluxOf (P : ChartParams) (F : FluxData) (β : ℝ) (y : Space) : Space →L[ℝ] Space :=
  (innerSL ℝ (ofComponents (radialVec y))).smulRight (atomOf P F β y)

structure IsFluxData (F : FluxData) : Prop where
  plus_shape : ∀ j ∈ F.harmonics, IsFluxSpline (F.plusAmp j)
  minus_shape : ∀ j ∈ F.harmonics, 1 ≤ j → IsFluxSpline (F.minusAmp j)
  height_shape : ∀ j ∈ F.harmonics, IsFluxSpline (F.heightAmp j)
  height_zero_real : 0 ∈ F.harmonics → (F.heightAmp 0).IsReal

structure AtomFamily (k : ℕ) where
  indices : Finset (Fin k → ℕ)
  coef : (Fin k → ℕ) → AtomData

def AtomFamily.eval {k : ℕ} (P : ChartParams) (F : AtomFamily k) (phase : (Fin k → ℝ) → ℝ)
    (p : Fin k → ℝ) (y : Space) : Space :=
  ∑ γ ∈ F.indices, multiPow γ p • atomOf P (F.coef γ) (phase p) y

structure AuxData (k : ℕ) where
  actuatorData : Fin k → FieldData
  pinData : Fin k → FieldData
  pinScale : Fin k → ℝ
  supportBreak : ℝ
  adjointFamily : Fin k → FieldFamily k
  sharpSum : Fin k → AtomFamily k
  sharpLead : Fin k → ℝ
  phaseBase : ℝ
  phaseSlope : Fin k → ℝ
  adjointPressure : Fin k → (Fin k → ℕ) → PressureData
  dualFamily : Fin k → AtomFamily k
  potentialFamily : Fin k → AtomFamily k
  fluxData : Fin k → (Fin k → ℕ) → FluxData

namespace AuxData

variable {k : ℕ} (A : AuxData k)

def phase (p : Fin k → ℝ) : ℝ := A.phaseBase + ∑ j, A.phaseSlope j * p j

def actuatorField (P : ChartParams) (i : Fin k) : Space → Space := fieldOf P (A.actuatorData i) A.phaseBase

def pinPotentialField (P : ChartParams) (l : Fin k) : Space → Space := fieldOf P (A.pinData l) A.phaseBase

def smoothPinField (P : ChartParams) (l : Fin k) (y : Space) : Space →L[ℝ] Space :=
  (A.pinScale l)⁻¹ • fderiv ℝ (A.pinPotentialField P l) y

def adjointField (P : ChartParams) (j : Fin k) (p : Fin k → ℝ) : Space → Space :=
  (A.adjointFamily j).eval P A.phase p

def sharpField (P : ChartParams) (ν : ℝ) (j : Fin k) (p : Fin k → ℝ) (y : Space) : Space :=
  A.sharpLead j • A.adjointField P j p y - (A.sharpSum j).eval P A.phase p y - ν • A.adjointField P j p y

def dualFieldOf (P : ChartParams) (j : Fin k) (p : Fin k → ℝ) : Space → Space :=
  (A.dualFamily j).eval P A.phase p

def potentialFieldOf (P : ChartParams) (j : Fin k) (p : Fin k → ℝ) : Space → Space :=
  (A.potentialFamily j).eval P A.phase p

def fluxFieldOf (P : ChartParams) (j : Fin k) (p : Fin k → ℝ) (y : Space) : Space →L[ℝ] Space :=
  ∑ γ ∈ (A.adjointFamily j).indices, multiPow γ p • fluxOf P (A.fluxData j γ) (A.phase p) y

def adjointPressureField (P : ChartParams) (j : Fin k) (p : Fin k → ℝ) (y : Space) : ℝ :=
  ∑ γ ∈ (A.adjointFamily j).indices, multiPow γ p * pressureOf P (A.adjointPressure j γ) (A.phase p) y

end AuxData

structure IsAuxData (P : ChartParams) {k : ℕ} (A : AuxData k) : Prop where
  break_pos : 0 < A.supportBreak
  break_lt : A.supportBreak < 1
  actuator_shape : ∀ i, ∃ e, IsCompactFieldData P e A.supportBreak (A.actuatorData i)
  pin_shape : ∀ l, ∃ e, IsCompactFieldData P e A.supportBreak (A.pinData l)
  pinScale_pos : ∀ l, 0 < A.pinScale l
  adjoint_down : ∀ j, IsDownClosed (A.adjointFamily j).indices
  adjoint_shape : ∀ j, ∀ γ ∈ (A.adjointFamily j).indices, IsFieldData P 3 ((A.adjointFamily j).coef γ)
  sharp_shape : ∀ j, ∀ γ ∈ (A.sharpSum j).indices, IsAtomData P ((A.sharpSum j).coef γ)
  pressure_shape : ∀ j, ∀ γ ∈ (A.adjointFamily j).indices, IsPressureData P (A.adjointPressure j γ) ∧
    (3 ≤ (A.adjointPressure j γ).secondHigh ∨
      ∀ n ∈ (A.adjointPressure j γ).modes, ∀ x < cellCount ((A.adjointPressure j γ).secondAmp n).mesh.xBreaks,
        ((A.adjointPressure j γ).secondAmp n).piece (cellCount ((A.adjointPressure j γ).secondAmp n).mesh.tBreaks - 1) x = 0)
  dual_shape : ∀ j, ∀ γ ∈ (A.dualFamily j).indices, IsAtomData P ((A.dualFamily j).coef γ)
  potential_shape : ∀ j, ∀ γ ∈ (A.potentialFamily j).indices, IsAtomData P ((A.potentialFamily j).coef γ)
  flux_shape : ∀ j, ∀ γ ∈ (A.adjointFamily j).indices, IsFluxData (A.fluxData j γ)

structure IsAuxInstance {k N : ℕ} (D : ProfileData k) (A : AuxData k) (c : FracCellData k N) : Prop where
  phaseBase_eq : A.phaseBase = D.phase 0
  phaseSlope_eq : ∀ j, A.phaseSlope j = -(2 * D.power * (D.chart.m : ℝ) * D.rateSlope j)
  actuator_eq : ∀ i, c.actuator i = A.actuatorField D.chart i
  actuatorGrad_eq : ∀ i, c.actuatorGrad i = fun y => fderiv ℝ (A.actuatorField D.chart i) y
  smoothPin_eq : ∀ l, c.smoothPin l = A.smoothPinField D.chart l
  adjoint_eq : ∀ j p, c.adjoint j p = A.adjointField D.chart j p
  adjointSharp_eq : ∀ j p, c.adjointSharp j p = A.sharpField D.chart c.splitVisc j p

def amplitudeFieldAt {k : ℕ} (D : ProfileData k) (i : Fin k) (p : Fin k → ℝ) (y : Space) : Space :=
  fieldOf D.chart (D.part (Pi.single i 1)) (D.phase p) y

def inverseSquarePartOf (α : ℝ) {k N : ℕ} (D : ProfileData k) (d : FracCertData k N) (j : Fin k)
    (p : Fin k → ℝ) (Dd : Reduction.AdjointDual k) (y : Space) : Space :=
  Dd.remainderField α d j p y -
    ∑ i ∈ Finset.univ \ Dd.exactSet, p i • Reduction.convectionAdjointField (amplitudeFieldAt D i p)
      (fun z => fderiv ℝ (amplitudeFieldAt D i p) z) (d.adjoint j p) Dd.adjointGrad y

end GivenFields

end CellCert

end Breakdown

end
end

section

open MeasureTheory Polynomial

open scoped Interval

noncomputable section

namespace Breakdown

namespace CellCert

namespace Spectral

open SteadyCert

def evenSeries (μ : ℝ) (p : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1), (μ ^ i)⁻¹ • (derivative^[2 * i] p)

def intervalSmoothed (μ : ℝ) (p : ℝ[X]) (x : ℝ) : ℝ :=
  p.eval x - (evenSeries μ p).eval x
    + ((evenSeries μ p).eval 1 + (evenSeries μ p).eval (-1)) / (2 * Real.cosh (Real.sqrt μ))
      * Real.cosh (Real.sqrt μ * x)
    + ((evenSeries μ p).eval 1 - (evenSeries μ p).eval (-1)) / (2 * Real.sinh (Real.sqrt μ))
      * Real.sinh (Real.sqrt μ * x)

def IntervalCertificate (q : ℕ) (μ v : ℝ) : Prop :=
  0 < μ ∧ ∀ p : ℝ[X], p.natDegree ≤ q →
    (∫ x in (-1 : ℝ)..1, intervalSmoothed μ p x * p.eval x) ≤ v * ∫ x in (-1 : ℝ)..1, p.eval x ^ 2

def axisFunctional (i : ℕ) (χ : ℝ → ℝ) (μ : ℝ) (p : ℝ[X]) : ℝ :=
  ∫ r in (0 : ℝ)..1, ((1 - χ r) ^ 2 * p.eval r ^ 2
    + μ⁻¹ * (deriv (fun s => χ s * p.eval s) r ^ 2 + (i : ℝ) ^ 2 * χ r ^ 2 * p.eval r ^ 2 / r ^ 2)) * r

def AxisCertificate (q : ℕ) (μ v : ℝ) (χ : ℝ → ℝ) : Prop :=
  0 < μ ∧ χ 1 = 0 ∧ (∃ K, LipschitzWith K χ) ∧
    ∀ i : ℕ, i ≤ 1 → ∀ p : ℝ[X], p.natDegree ≤ q → (i = 1 → X ∣ p) →
      axisFunctional i χ μ p ≤ v * ∫ r in (0 : ℝ)..1, p.eval r ^ 2 * r

def AxisGradientBound (q : ℕ) (M : ℝ) : Prop :=
  ∀ i : ℕ, i ≤ 1 → ∀ p : ℝ[X], p.natDegree ≤ q → (i = 1 → X ∣ p) →
    (∫ r in (0 : ℝ)..1, ((derivative p).eval r ^ 2 + (i : ℝ) ^ 2 * p.eval r ^ 2 / r ^ 2) * r)
      ≤ M * ∫ r in (0 : ℝ)..1, p.eval r ^ 2 * r

def certMin (S : Finset (ℝ × ℝ)) (μ : ℝ) : ℝ :=
  sInf (insert 1 {v | ∃ ν, (ν, v) ∈ S ∧ ν ≤ μ})

def intervalClosed (q : ℕ) (μ : ℝ) : ℝ :=
  4 / Real.sqrt 3 * ((q : ℝ) + 1) ^ 2 * μ ^ (-(1 / 2 : ℝ)) + (1 / 2) * ((q : ℝ) + 1) ^ 4 * μ⁻¹

def axisClosed (q : ℕ) (M μ : ℝ) : ℝ :=
  8 * Real.sqrt 6 / 3 * ((q : ℝ) + 1) ^ 2 * μ ^ (-(1 / 2 : ℝ)) + 2 * M * μ⁻¹

structure CellBlock where
  innerRadius : ℝ
  outerRadius : ℝ
  lowerHeight : ℝ
  upperHeight : ℝ
  degree : ℕ
  mode : ℕ
  onAxis : Bool

structure SpectralData where
  block : ℕ → CellBlock
  intervalCerts : ℕ → Finset (ℝ × ℝ)
  axisCerts : ℕ → Finset (ℝ × ℝ)
  axisCutoff : ℕ → ℝ × ℝ → ℝ → ℝ
  axisGradient : ℕ → ℝ

namespace SpectralData

variable (sd : SpectralData)

def intervalUpper (q : ℕ) (μ : ℝ) : ℝ := min (certMin (sd.intervalCerts q) μ) (intervalClosed q μ)

def axisUpper (q : ℕ) (μ : ℝ) : ℝ :=
  min (certMin (sd.axisCerts q) μ) (if 24 ≤ μ then axisClosed q (sd.axisGradient q) μ else 1)

def blockSpectral (β : ℕ) (lam : ℝ) : ℝ :=
  if (sd.block β).onAxis then
    min 1 (sd.axisUpper (sd.block β).degree (lam * ((sd.block β).outerRadius - (sd.block β).innerRadius) ^ 2)
      + sd.intervalUpper (sd.block β).degree
          (lam * ((sd.block β).upperHeight - (sd.block β).lowerHeight) ^ 2 / 4))
  else
    min 1 ((sd.block β).outerRadius / (sd.block β).innerRadius
      * (sd.intervalUpper (sd.block β).degree
            (lam * ((sd.block β).outerRadius - (sd.block β).innerRadius) ^ 2 / 4)
        + sd.intervalUpper (sd.block β).degree
            (lam * ((sd.block β).upperHeight - (sd.block β).lowerHeight) ^ 2 / 4)
        + ratioFn lam (((sd.block β).mode + 1 : ℝ) ^ 2 / (sd.block β).innerRadius ^ 2)))

def tailFormula (Λ : ℝ) (β : ℕ) : ℝ :=
  if (sd.block β).onAxis then
    ((sd.block β).degree + 1 : ℝ) ^ 2 * (8 * Real.sqrt 6 / 3 / ((sd.block β).outerRadius - (sd.block β).innerRadius)
        + 8 / Real.sqrt 3 / ((sd.block β).upperHeight - (sd.block β).lowerHeight))
      + Λ ^ (-(1 / 2 : ℝ)) * (2 * sd.axisGradient (sd.block β).degree
          / ((sd.block β).outerRadius - (sd.block β).innerRadius) ^ 2
        + 2 * ((sd.block β).degree + 1 : ℝ) ^ 4 / ((sd.block β).upperHeight - (sd.block β).lowerHeight) ^ 2)
  else
    (sd.block β).outerRadius / (sd.block β).innerRadius
      * (8 / Real.sqrt 3 * ((sd.block β).degree + 1 : ℝ) ^ 2
          * (1 / ((sd.block β).outerRadius - (sd.block β).innerRadius)
            + 1 / ((sd.block β).upperHeight - (sd.block β).lowerHeight))
        + Λ ^ (-(1 / 2 : ℝ)) * (2 * ((sd.block β).degree + 1 : ℝ) ^ 4
            * (1 / ((sd.block β).outerRadius - (sd.block β).innerRadius) ^ 2
              + 1 / ((sd.block β).upperHeight - (sd.block β).lowerHeight) ^ 2)
          + ((sd.block β).mode + 1 : ℝ) ^ 2 / (sd.block β).innerRadius ^ 2))

end SpectralData

def radialCoord (y : Space) : ℝ := Real.sqrt (y 0 ^ 2 + y 1 ^ 2)

def cellSolid (g : CellBlock) (s : Fin 2) : Set Space :=
  {y | g.innerRadius ≤ radialCoord y ∧ radialCoord y ≤ g.outerRadius ∧
    g.lowerHeight ≤ (if s = 0 then y 2 else -y 2) ∧ (if s = 0 then y 2 else -y 2) ≤ g.upperHeight}

end Spectral

end CellCert

end Breakdown

end
end

section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace GivenModel

open SteadyCert CellAnalysis

structure CellMesh where
  cellCount : ℕ
  box : Fin cellCount → CellBox
  outerSize : ℝ

namespace CellMesh

variable (M : CellMesh)

def region : Set Space := ⋃ K, (M.box K).solid

def piece (K : Fin M.cellCount) : Set Space :=
  (M.box K).solid \ ⋃ K' ∈ Finset.univ.filter (fun K' => K' < K), (M.box K').solid

def piecewise {E : Type*} [AddCommMonoid E] (f : Fin M.cellCount → Space → E) (y : Space) : E :=
  ∑ K, Set.indicator (M.piece K) (f K) y

end CellMesh

structure IsCellMesh (M : CellMesh) : Prop where
  boxes : ∀ K, IsCellBox (M.box K)
  outerSize_pos : 0 < M.outerSize
  boxes_inside : ∀ K, (M.box K).r₂ ≤ M.outerSize ∧ (M.box K).z₂ ≤ M.outerSize
  interiors_disjoint : ∀ K K', K ≠ K' →
    (M.box K).r₂ ≤ (M.box K').r₁ ∨ (M.box K').r₂ ≤ (M.box K).r₁ ∨
      (M.box K).z₂ ≤ (M.box K').z₁ ∨ (M.box K').z₂ ≤ (M.box K).z₁
  boxes_cover : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ M.outerSize → 0 ≤ p.2 → p.2 ≤ M.outerSize →
    ∃ K, p ∈ (M.box K).rect

def CellPoly (d : ℕ) : Type := Fin (d + 1) → Fin (d + 1) → ℂ

def evalPoly {d : ℕ} (P : CellPoly d) (r z : ℝ) : ℂ :=
  ∑ j, ∑ l, P j l * ((r : ℂ) ^ (j : ℕ)) * ((z : ℂ) ^ (l : ℕ))

def harmonicValue (m : ℕ) {d J : ℕ} (P : Fin (J + 1) → CellPoly d) (y : Space) : ℝ :=
  (∑ β : Fin (J + 1), (((if (β : ℕ) = 0 then (1 : ℝ) else 2) : ℝ) : ℂ) * evalPoly (P β) (cylRadius y) |cylHeight y| *
    Complex.exp ((azimuth m (β : ℤ) * cylAngle y : ℝ) * Complex.I)).re

def vectorSign (y : Space) (a : Fin 3) : ℝ := if cylHeight y < 0 ∧ a = 2 then -1 else 1

def pseudoSign (y : Space) (a : Fin 3) : ℝ := if cylHeight y < 0 then -vectorSign y a else 1

def vectorOf (m : ℕ) {d J : ℕ} (P : Fin (J + 1) → Fin 3 → CellPoly d) (y : Space) : Space :=
  cartOfFrame (cylAngle y) (fun a => vectorSign y a * harmonicValue m (fun β => P β a) y)

def pseudoOf (m : ℕ) {d J : ℕ} (P : Fin (J + 1) → Fin 3 → CellPoly d) (y : Space) : Space :=
  cartOfFrame (cylAngle y) (fun a => pseudoSign y a * harmonicValue m (fun β => P β a) y)

def tensorOf (m : ℕ) {d J : ℕ} (P : Fin (J + 1) → Fin 3 → Fin 3 → CellPoly d) (y : Space) : Space →L[ℝ] Space :=
  cartOpOfFrame (cylAngle y) (fun a b => vectorSign y a * vectorSign y b * harmonicValue m (fun β => P β a b) y)

def pseudoTensorOf (m : ℕ) {d J : ℕ} (P : Fin (J + 1) → Fin 3 → Fin 3 → CellPoly d) (y : Space) :
    Space →L[ℝ] Space :=
  cartOpOfFrame (cylAngle y) (fun a b => pseudoSign y a * vectorSign y b * harmonicValue m (fun β => P β a b) y)

structure ModelData (M : CellMesh) (k : ℕ) where
  degree : ℕ
  columnDegree : ℕ
  harmonicCount : ℕ
  harmonicsOf : Fin M.cellCount → ℕ
  velocity : Fin M.cellCount → Fin (harmonicCount + 1) → Fin 3 → CellPoly degree
  curl : Fin M.cellCount → Fin (harmonicCount + 1) → Fin 3 → CellPoly degree
  strain : Fin M.cellCount → Fin (harmonicCount + 1) → Fin 3 → Fin 3 → CellPoly degree
  curlGrad : Fin M.cellCount → Fin (harmonicCount + 1) → Fin 3 → Fin 3 → CellPoly degree
  actuator : Fin k → Fin M.cellCount → Fin (harmonicCount + 1) → Fin 3 → CellPoly columnDegree
  actuatorGrad : Fin k → Fin M.cellCount → Fin (harmonicCount + 1) → Fin 3 → Fin 3 → CellPoly columnDegree
  pinField : Fin k → Fin M.cellCount → Fin (harmonicCount + 1) → Fin 3 → Fin 3 → CellPoly columnDegree
  pin : Fin k → Fin M.cellCount → Fin (harmonicCount + 1) → Fin 3 → Fin 3 → CellPoly columnDegree

structure IsModelData {M : CellMesh} {k : ℕ} (D : ModelData M k) : Prop where
  strain_symm : ∀ K β a b, D.strain K β a b = D.strain K β b a
  curlGrad_traceFree : ∀ K β, ∀ j l, ∑ a : Fin 3, D.curlGrad K β a a j l = 0
  harmonics_le : ∀ K, D.harmonicsOf K ≤ D.harmonicCount
  zero_above : ∀ K (β : Fin (D.harmonicCount + 1)), D.harmonicsOf K < (β : ℕ) →
    (∀ a i j, D.velocity K β a i j = 0) ∧ (∀ a i j, D.curl K β a i j = 0) ∧
      (∀ a b i j, D.strain K β a b i j = 0) ∧ (∀ a b i j, D.curlGrad K β a b i j = 0)

namespace ModelData

variable {M : CellMesh} {k : ℕ} (D : ModelData M k) (m : ℕ)

def velocityField : Space → Space := M.piecewise (fun K => vectorOf m (D.velocity K))

def curlField : Space → Space := M.piecewise (fun K => pseudoOf m (D.curl K))

def strainField (centreGrad : Space → (Space →L[ℝ] Space)) (y : Space) : Space →L[ℝ] Space :=
  M.piecewise (fun K => tensorOf m (D.strain K)) y + Set.indicator M.regionᶜ (fun z => symPart (centreGrad z)) y

def curlGradField (centreSecond : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (y : Space) : Space →L[ℝ] Space :=
  M.piecewise (fun K => pseudoTensorOf m (D.curlGrad K)) y
    + Set.indicator M.regionᶜ (fun z => curlGradMatrix (centreSecond z)) y

def actuatorField (i : Fin k) : Space → Space := M.piecewise (fun K => vectorOf m (D.actuator i K))

def actuatorGradField (i : Fin k) : Space → (Space →L[ℝ] Space) :=
  M.piecewise (fun K => tensorOf m (D.actuatorGrad i K))

def pinFieldField (i : Fin k) : Space → (Space →L[ℝ] Space) := M.piecewise (fun K => tensorOf m (D.pinField i K))

def pinValueField (i : Fin k) : Space → (Space →L[ℝ] Space) := M.piecewise (fun K => tensorOf m (D.pin i K))

end ModelData

structure IsModelInstance {k N : ℕ} (c : FracCellData k N) (M : CellMesh) (D : ModelData M k) : Prop where
  region_eq : c.cellRegion = M.region
  velocity_eq : c.modelVelocity = D.velocityField c.order
  curl_eq : c.modelCurl = D.curlField c.order
  strain_eq : c.modelStrain = D.strainField c.order c.centreGrad
  curlGrad_eq : c.modelCurlGrad = D.curlGradField c.order c.centreSecond
  actuator_eq : ∀ i, c.modelActuator i = D.actuatorField c.order i
  actuatorGrad_eq : ∀ i, c.modelActuatorGrad i = D.actuatorGradField c.order i
  pinField_eq : ∀ i, c.modelPinField i = D.pinFieldField c.order i
  pin_eq : ∀ i, c.pin i = D.pinValueField c.order i

end GivenModel

namespace GivenModel

open SteadyCert CellAnalysis

def polyDr {d : ℕ} (P : CellPoly d) (r z : ℝ) : ℂ :=
  ∑ j, ∑ l, P j l * ((j : ℕ) : ℂ) * ((r : ℂ) ^ ((j : ℕ) - 1)) * ((z : ℂ) ^ (l : ℕ))

def polyDz {d : ℕ} (P : CellPoly d) (r z : ℝ) : ℂ :=
  ∑ j, ∑ l, P j l * ((r : ℂ) ^ (j : ℕ)) * ((l : ℕ) : ℂ) * ((z : ℂ) ^ ((l : ℕ) - 1))

def IsSolenoidalProfile {d : ℕ} (k : ℝ) (Φ : Fin 3 → CellPoly d) : Prop :=
  ∀ r z : ℝ, (r : ℂ) * polyDr (Φ 0) r z + evalPoly (Φ 0) r z + Complex.I * (k : ℂ) * evalPoly (Φ 1) r z
    + (r : ℂ) * polyDz (Φ 2) r z = 0

structure RowData (M : CellMesh) (N : ℕ) where
  degree : ℕ
  cell : Fin N → Fin M.cellCount
  harmonic : Fin N → ℕ
  profile : Fin N → Fin 3 → CellPoly degree
  cellWeight : Fin M.cellCount → ℝ
  partner : Fin N → Fin N
  positive : Fin N → Bool

namespace RowData

variable {M : CellMesh} {N : ℕ} (R : RowData M N) (m : ℕ)

def testField (a : Fin N) (y : Space) : Space :=
  Set.indicator (M.box (R.cell a)).solid
    (fun z => cartOfFrame (cylAngle z) (fun c => vectorSign z c *
      (evalPoly (R.profile a c) (cylRadius z) |cylHeight z| *
        Complex.exp ((azimuth m (R.harmonic a : ℤ) * cylAngle z : ℝ) * Complex.I)).re)) y

def modePairDensity (zeroMode : Prop) [Decidable zeroMode] (A B : Fin 3 → ℂ) : ℝ :=
  if zeroMode then ∑ c : Fin 3, (A c).re * (B c).re else (1 / 2 : ℝ) * ∑ c : Fin 3, (A c * (starRingEnd ℂ) (B c)).re

open Classical in
def testPairing : Matrix (Fin N) (Fin N) ℝ := fun a b =>
  if R.cell a = R.cell b ∧ R.harmonic a = R.harmonic b then
    2 * (2 * Real.pi) * ∫ p in (M.box (R.cell a)).rect, p.1 *
      modePairDensity (R.harmonic a = 0) (fun c => evalPoly (R.profile a c) p.1 p.2)
        (fun c => evalPoly (R.profile b c) p.1 p.2)
  else 0

open Classical in
def mix : Matrix (Fin N) (Fin N) ℝ :=
  if h : R.testPairing.IsHermitian then h.cfc (fun x => Real.sqrt x⁻¹) else 0

def rowField (a : Fin N) (y : Space) : Space := ∑ b, R.mix a b • R.testField m b y

def rowWeightOf (a : Fin N) : ℝ := R.cellWeight (R.cell a)

end RowData

structure IsRowData {M : CellMesh} {N : ℕ} (R : RowData M N) (m : ℕ) (rowMax : ℝ) : Prop where
  pairing_posDef : R.testPairing.PosDef
  profile_solenoidal : ∀ a, IsSolenoidalProfile (azimuth m (R.harmonic a : ℤ)) (R.profile a)
  cellWeight_pos : ∀ K, 0 < R.cellWeight K
  cellWeight_le : ∀ K, R.cellWeight K ≤ rowMax
  axis_zeroMode : ∀ a, (M.box (R.cell a)).r₁ = 0 → R.harmonic a = 0
  axis_regular : ∀ a, (M.box (R.cell a)).r₁ = 0 → ∀ l, R.profile a 0 0 l = 0 ∧ R.profile a 1 0 l = 0
  normal_degree : ∀ a (j : Fin (R.degree + 1)), R.profile a 0 j (Fin.last R.degree) = 0 ∧ R.profile a 2 (Fin.last R.degree) j = 0
  partner_invol : ∀ a, R.partner (R.partner a) = a
  partner_cell : ∀ a, R.cell (R.partner a) = R.cell a
  partner_harmonic : ∀ a, R.harmonic (R.partner a) = R.harmonic a
  partner_zero : ∀ a, R.harmonic a = 0 → R.partner a = a
  partner_sign : ∀ a, R.harmonic a ≠ 0 → R.positive (R.partner a) = !R.positive a
  partner_profile : ∀ a, R.harmonic a ≠ 0 → R.positive a = true →
    ∀ c j l, R.profile (R.partner a) c j l = Complex.I * R.profile a c j l

def cellWeightField (M : CellMesh) (τ : Fin M.cellCount → ℝ) : Space → ℝ := M.piecewise (fun K _ => τ K)

structure IsRowInstance {k N : ℕ} (c : FracCellData k N) (M : CellMesh) (R : RowData M N) : Prop where
  region_eq : c.cellRegion = M.region
  row_eq : c.row = R.rowField c.order
  rowWeight_eq : c.rowWeight = R.rowWeightOf
  cellWeight_eq : c.cellWeight = cellWeightField M R.cellWeight

def boxRadius (L : ℝ) (y : Space) : ℝ :=
  if max (cylRadius y) |cylHeight y| = 0 then L else L * ‖y‖ / max (cylRadius y) |cylHeight y|

end GivenModel

namespace GivenModel

open SteadyCert CellAnalysis CellFormula

structure IsRowsInstance {k N slots : ℕ} (c : FracCellData k N) (M : CellMesh) (RD : RowData M N)
    (K₀ : Fin M.cellCount) (R : CellRows N slots k) : Prop where
  region_eq : c.cellRegion = M.region
  row_eq : c.row = RD.rowField c.order
  rowSet_eq : ∀ a, a ∈ R.rowSet ↔ RD.cell a = K₀
  rowModeOf_eq : ∀ a ∈ R.rowSet, R.rowModeOf a = (RD.harmonic a : ℤ)
  rowModes_cover : ∀ a ∈ R.rowSet, (RD.harmonic a : ℤ) ∈ R.rowModes ∧ -(RD.harmonic a : ℤ) ∈ R.rowModes

def rowBlock (M : CellMesh) {N : ℕ} (RD : RowData M N) (m : ℕ) (a : Fin N) : Spectral.CellBlock where
  innerRadius := (M.box (RD.cell a)).r₁
  outerRadius := (M.box (RD.cell a)).r₂
  lowerHeight := (M.box (RD.cell a)).z₁
  upperHeight := (M.box (RD.cell a)).z₂
  degree := RD.degree
  mode := m * RD.harmonic a
  onAxis := decide ((M.box (RD.cell a)).r₁ = 0)

end GivenModel

end CellCert

end Breakdown

end
end

section

noncomputable section

namespace Breakdown

namespace CellCert

namespace GivenFields

open GivenModel

structure IsGivenData {k N : ℕ} (c : FracCellData k N) (D : ProfileData k) (A : AuxData k) (M : CellMesh)
    (MD : ModelData M k) (R : RowData M N) : Prop where
  profile : IsProfileData D
  profile_instance : IsProfileInstance D c.toFracCertData
  centre_instance : IsCentreInstance D c
  aux : IsAuxData D.chart A
  aux_instance : IsAuxInstance D A c
  mesh : IsCellMesh M
  model : IsModelData MD
  model_instance : IsModelInstance c M MD
  rows : IsRowData R c.order c.rowMax
  rows_instance : IsRowInstance c M R

end GivenFields

end CellCert

end Breakdown

end
end

section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace Reduction

open SteadyCert Assembly CellAnalysis

def polyPair (w : ℝ → ℝ) (a b : ℝ) (P Q : Polynomial ℝ) : ℝ :=
  ∫ x in Set.Icc a b, w x * P.eval x * Q.eval x

def orthoFamily (w : ℝ → ℝ) (a b : ℝ) : ℕ → Polynomial ℝ
  | n =>
    let q : Polynomial ℝ := Polynomial.X ^ n -
      ∑ i : Fin n, polyPair w a b (Polynomial.X ^ n) (orthoFamily w a b i) • orthoFamily w a b i
    (Real.sqrt (polyPair w a b q q))⁻¹ • q
termination_by n => n
decreasing_by all_goals simp_wf

def canonicalBases (K : CellBox) : CellBases where
  radialCoef := fun j i => (orthoFamily K.lineWeight K.r₁ K.r₂ j).coeff i
  heightCoef := fun l i => (orthoFamily (fun _ => 1) K.z₁ K.z₂ l).coeff i

open Classical in
def extendBases (K : CellBox) (D : ℕ) (B₀ : CellBases) : CellBases where
  radialCoef := fun j i => if j ≤ D then B₀.radialCoef j i else (canonicalBases K).radialCoef j i
  heightCoef := fun l i => if l ≤ D then B₀.heightCoef l i else (canonicalBases K).heightCoef l i

structure IsGivenBases (K : CellBox) (D : ℕ) (B₀ : CellBases) : Prop where
  radial_leading : ∀ j ≤ D, 0 < B₀.radialCoef j j
  height_leading : ∀ l ≤ D, 0 < B₀.heightCoef l l
  radial_orthonormal : ∀ j ≤ D, ∀ j' ≤ D,
    ∫ r in Set.Icc K.r₁ K.r₂, K.lineWeight r * B₀.radialPoly j r * B₀.radialPoly j' r = if j = j' then 1 else 0
  height_orthonormal : ∀ l ≤ D, ∀ l' ≤ D,
    ∫ z in Set.Icc K.z₁ K.z₂, B₀.heightPoly l z * B₀.heightPoly l' z = if l = l' then 1 else 0

def angularConst (K : CellBox) : ℝ := CellBox.angularWeight K 1

structure WeightData where
  J : ℕ
  JB : ℕ
  JC : ℕ
  energy : ℝ
  vorticity : ℝ
  shift : ℝ
  resolvedCurl : ℝ
  resolvedStrain : ℝ
  resolvedVelocity : ℝ
  curlBand : ℝ
  curlOut : ℝ
  strainBase : ℝ
  strainQuad : ℝ
  meanConst : ℝ
  waveConst : ℝ
  lamMax : ℝ
  weightMax : ℝ
  rLo : ℝ
  rHi : ℝ

namespace WeightData

variable (W : WeightData)

def kEff (m : ℕ) (n : ℤ) : ℝ :=
  if n.natAbs ≤ max (W.J + W.JB) W.JC then modeNumber m n else ((W.J + W.JB + 1 : ℕ) : ℝ) * m

def strainAt (K : CellBox) (S : CellScalars) (k : ℝ) (isBand : Bool) : ℝ :=
  W.strainBase + W.rHi * (if isBand then 0 else S.penaltyStrain)
    + 2 * W.meanConst * W.rHi * K.r₂ / (k - 1)
    + (W.strainQuad + W.rHi * (if isBand then 0 else S.penaltyVelocity)) * K.r₂ ^ 2 / (k - 1) ^ 2

def symAt (K : CellBox) (S : CellScalars) (j l : ℕ) (k : ℝ) (isBand : Bool) : ℝ :=
  W.energy * (CellScalars.tailLam K j l + angularConst K * (max (k - 2) 0) ^ 2)
    - W.strainAt K S k isBand

def antiAt (K : CellBox) (S : CellScalars) (j l : ℕ) (k : ℝ) (isBand : Bool) : ℝ :=
  (W.energy + 2 * W.vorticity) * (CellScalars.tailLam K j l + angularConst K * (max (k - 1) 0) ^ 2)
    - 2 * (if isBand then W.curlBand else W.curlOut) - W.strainAt K S k isBand

end WeightData

structure IsWeightForm {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (W : WeightData) : Prop where
  resolved_eq : S.resolved = Finset.Icc (-(W.J : ℤ)) W.J
  band_eq : S.band = Finset.Icc (-((W.J + W.JB : ℕ) : ℤ)) ((W.J + W.JB : ℕ) : ℤ) \ Finset.Icc (-(W.J : ℤ)) W.J
  energy_form : ∀ n, S.energyWeight n = W.energy
  vorticity_form : ∀ n, S.vorticityWeight n = W.vorticity
  shift_form : ∀ n, S.tailShift n = if n ∈ S.resolved then W.shift else 0
  curl_form : ∀ n, S.curlAbsorb n =
    if n ∈ S.resolved then W.resolvedCurl else if n ∈ S.band then W.curlBand else W.curlOut
  strain_form : ∀ n, S.strainAbsorb n =
    if n ∈ S.resolved then W.resolvedStrain else W.strainAt K S (W.kEff c.order n) (decide (n ∈ S.band))
  velocity_form : ∀ n, S.velocityAbsorb n = if n ∈ S.resolved then W.resolvedVelocity else 0
  sym_form : ∀ n j l, S.symWeight n j l = S.energyWeight n * (CellScalars.tailLam K j l
    + CellBox.angularWeight K n * (max (modeNumber c.order n - 2) 0) ^ 2) - S.strainAbsorb n - S.tailShift n
  anti_form : ∀ n j l, S.antiWeight n j l = (S.energyWeight n + 2 * S.vorticityWeight n) * (CellScalars.tailLam K j l
    + CellBox.angularWeight K n * (max (modeNumber c.order n - 1) 0) ^ 2)
    - 2 * S.curlAbsorb n - S.strainAbsorb n - S.tailShift n
  vel_form : ∀ n j l, S.velWeight n j l =
    S.tailShift n * (if S.degHigh ≤ j then radialEigen K j else heightEigen K l) - S.velocityAbsorb n

structure IsWeightTests (α : ℝ) {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (W : WeightData) :
    Prop where
  order_ge : 3 ≤ c.order
  energy_pos : 0 < W.energy
  energy_le : W.energy ≤ c.innerWeight - c.coercivity
  vorticity_nonneg : 0 ≤ W.vorticity
  vorticity_le : W.vorticity ≤ c.splitVisc - c.innerWeight
  shift_nonneg : 0 ≤ W.shift
  floor_pos : 0 < S.weightFloor
  range_pos : 0 ≤ W.rLo
  range_spec : ∀ p ∈ K.rect, p.1 ≠ 0 → W.rLo ≤ CellScalars.rHat K p ∧ CellScalars.rHat K p ≤ W.rHi
  mean_le : ∀ p ∈ K.rect, Exterior.traceFreeConst * S.meanGradBound p ≤ 2 * W.meanConst
  wave_le : ∀ p ∈ K.rect, Exterior.traceFreeConst * S.waveGradBound p ≤ 2 * W.waveConst
  lam_le : ∀ p ∈ K.rect, S.strainBound p ≤ W.lamMax
  weight_le : ∀ p ∈ K.rect, CellScalars.sampleWeight c p ≤ W.weightMax
  splitLength_pos : 0 < S.splitLength
  consts_nonneg : 0 ≤ W.meanConst ∧ 0 ≤ W.waveConst ∧ 0 ≤ c.coercivity
  penalties_nonneg : 0 ≤ S.penaltyStrain ∧ 0 ≤ S.penaltyCurl ∧ 0 ≤ S.penaltyVelocity
  curl_band_ge : max (W.rLo * (W.lamMax - (1 - 3 / (4 * α) - c.curlWeight)))
      (W.rHi * (W.lamMax - (1 - 3 / (4 * α) - c.curlWeight))) ≤ W.curlBand
  curl_out_ge : max (W.rLo * (W.lamMax + S.penaltyCurl - (1 - 3 / (4 * α) - c.curlWeight)))
      (W.rHi * (W.lamMax + S.penaltyCurl - (1 - 3 / (4 * α) - c.curlWeight))) ≤ W.curlOut
  strain_base_ge : max (W.rLo * (W.waveConst * S.splitLength - (c.curlWeight - c.coercivity * W.weightMax)))
      (W.rHi * (W.waveConst * S.splitLength - (c.curlWeight - c.coercivity * W.weightMax))) ≤ W.strainBase
  strain_quad_ge : W.rHi * W.waveConst / S.splitLength ≤ W.strainQuad
  sym_resolved_radial : S.weightFloor ≤ W.energy * CellScalars.tailLam K (S.degHigh + 1) 0 - W.resolvedStrain - W.shift
  sym_resolved_height : S.weightFloor ≤ W.energy * CellScalars.tailLam K 0 (S.degHigh + 1) - W.resolvedStrain - W.shift
  anti_resolved_radial : S.weightFloor ≤
    (W.energy + 2 * W.vorticity) * CellScalars.tailLam K (S.degHigh + 1) 0 - 2 * W.resolvedCurl - W.resolvedStrain - W.shift
  anti_resolved_height : S.weightFloor ≤
    (W.energy + 2 * W.vorticity) * CellScalars.tailLam K 0 (S.degHigh + 1) - 2 * W.resolvedCurl - W.resolvedStrain - W.shift
  sym_band : S.weightFloor ≤ W.symAt K S 0 0 (((W.J + 1 : ℕ) : ℝ) * c.order) true
  sym_out : S.weightFloor ≤ W.symAt K S 0 0 (((W.J + W.JB + 1 : ℕ) : ℝ) * c.order) false
  anti_band : S.weightFloor ≤ W.antiAt K S 0 0 (((W.J + 1 : ℕ) : ℝ) * c.order) true
  anti_out : S.weightFloor ≤ W.antiAt K S 0 0 (((W.J + W.JB + 1 : ℕ) : ℝ) * c.order) false
  vel_radial : S.weightFloor ≤ W.shift * radialEigen K S.degHigh - W.resolvedVelocity
  vel_height : S.weightFloor ≤ W.shift * heightEigen K S.degHigh - W.resolvedVelocity

def strainScalarMatrix (a : ℝ) : Matrix (Fin 12) (Fin 12) ℂ :=
  Matrix.diagonal (fun i => if i.val < 9 then (a : ℂ) else 0)

structure IsResolvedTests (α : ℝ) {k N : ℕ} (c : FracCellData k N) (S : CellScalars) (W : WeightData)
    (aS lowConst : ℝ) : Prop where
  local_form : ∀ n ∈ S.resolved, ∀ p, S.localMatrix n p = strainScalarMatrix aS
  lowConst_pos : 0 < lowConst
  curl_coef_nonneg : 0 ≤ 1 - 3 / (4 * α) - c.curlWeight
  strain_scalar_le : aS ≤ c.curlWeight - c.coercivity * W.weightMax
  resolved_curl_ge : max (W.rLo * W.lamMax) (W.rHi * W.lamMax) ≤ W.resolvedCurl
  resolved_strain_ge : max (W.rLo * (W.waveConst * S.splitLength + W.meanConst * lowConst - aS))
      (W.rHi * (W.waveConst * S.splitLength + W.meanConst * lowConst - aS)) ≤ W.resolvedStrain
  resolved_velocity_ge : W.rHi * (W.waveConst / S.splitLength + W.meanConst / lowConst) ≤ W.resolvedVelocity

end Reduction

end CellCert

end Breakdown

end
end

section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace Reduction

open SteadyCert Assembly CellAnalysis

structure IsFarFloorTests {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (W : WeightData)
    (F : FarMajorantData) : Prop where
  strain_resolved_radial :
    F.strainFloor ≤ W.energy * CellScalars.tailLam K (S.degNear + 1) 0 - W.resolvedStrain - W.shift
  strain_resolved_height :
    F.strainFloor ≤ W.energy * CellScalars.tailLam K 0 (S.degNear + 1) - W.resolvedStrain - W.shift
  anti_resolved_radial : F.strainFloor ≤
    (W.energy + 2 * W.vorticity) * CellScalars.tailLam K (S.degNear + 1) 0
      - 2 * W.resolvedCurl - W.resolvedStrain - W.shift
  anti_resolved_height : F.strainFloor ≤
    (W.energy + 2 * W.vorticity) * CellScalars.tailLam K 0 (S.degNear + 1)
      - 2 * W.resolvedCurl - W.resolvedStrain - W.shift
  strain_band_radial : F.strainFloor ≤ W.symAt K S (S.degNear + 1) 0 (((W.J + 1 : ℕ) : ℝ) * c.order) true
  strain_band_height : F.strainFloor ≤ W.symAt K S 0 (S.degNear + 1) (((W.J + 1 : ℕ) : ℝ) * c.order) true
  anti_band_radial : F.strainFloor ≤ W.antiAt K S (S.degNear + 1) 0 (((W.J + 1 : ℕ) : ℝ) * c.order) true
  anti_band_height : F.strainFloor ≤ W.antiAt K S 0 (S.degNear + 1) (((W.J + 1 : ℕ) : ℝ) * c.order) true
  velocity_radial : F.velocityFloor ≤ W.shift * radialEigen K S.degHigh - W.resolvedVelocity
  velocity_height : F.velocityFloor ≤ W.shift * heightEigen K (S.degNear + 1) - W.resolvedVelocity

structure IsTailColumnBound (K : CellBox) (B : CellBases) (D : ℕ) {I O : Type} [Fintype I] [Fintype O]
    (T : TailFamily I O) : Prop where
  outWeight_nonneg : ∀ o, 0 ≤ T.outWeight o
  radialBound_nonneg : ∀ i j, 0 ≤ T.radialBound i j
  heightBound_nonneg : ∀ i l, 0 ≤ T.heightBound i l
  radial_sections : ∀ i o c, ∀ z ∈ Set.Icc K.z₁ K.z₂, ∀ θ : ℝ,
    AEStronglyMeasurable (fun r => T.mult i o c (r, z) θ) (volume.restrict (Set.Icc K.r₁ K.r₂))
  height_sections : ∀ i o c, ∀ r ∈ Set.Icc K.r₁ K.r₂, ∀ θ : ℝ,
    AEStronglyMeasurable (fun z => T.mult i o c (r, z) θ) (volume.restrict (Set.Icc K.z₁ K.z₂))
  radial_columns : ∀ i, ∀ j ≤ T.inputDeg i, ∀ z ∈ Set.Ioo K.z₁ K.z₂, ∀ θ : ℝ,
    (∑ o, T.outWeight o * ∑ c, K.radialTail B D (fun r => T.mult i o c (r, z) θ * (B.radialPoly j r : ℂ)))
      ≤ T.radialBound i j ^ 2
  height_columns : ∀ i, ∀ l ≤ T.inputDeg i, ∀ r ∈ Set.Ioo K.r₁ K.r₂, ∀ θ : ℝ,
    (∑ o, T.outWeight o * ∑ c, K.heightTail B D (fun z => T.mult i o c (r, z) θ * (B.heightPoly l z : ℂ)))
      ≤ T.heightBound i l ^ 2

end Reduction

end CellCert

end Breakdown

end
end

section

open scoped ContDiff ENNReal

open MeasureTheory Matrix Polynomial

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellSystem

open SteadyCert Assembly Reduction GivenFields GivenModel Exterior Spectral CellAnalysis CellCoordinates CellFormula

open _root_.Breakdown.CellCert.Finite

structure IsRowTurnNumbers {k N : ℕ} (c : FracCellData k N) (M : CellMesh) (RD : RowData M N) (rate : ℝ) : Prop where
  order_ge : 2 ≤ c.order
  rate_nonneg : 0 ≤ rate
  const_ge : ∀ a, RD.harmonic a ≠ 0 → RD.cellWeight (RD.cell a) * (M.box (RD.cell a)).r₂ ^ 2 ≤ rate ^ 2

structure CellSumValues where
  pieceCount : ℕ
  pieceRhoLo : Fin pieceCount → ℝ
  pieceRhoHi : Fin pieceCount → Option ℝ
  pieceZLo : Fin pieceCount → ℝ
  pieceZHi : Fin pieceCount → Option ℝ
  pieceChart : Fin pieceCount → Option (ℝ × ℝ × ℝ × ℝ)
  chartScale : ℝ
  pieceSup : Fin pieceCount → ℝ
  pieceMass : Fin pieceCount → ℝ
  boxCount : ℕ
  boxRhoLo : Fin boxCount → ℝ
  boxRhoHi : Fin boxCount → Option ℝ
  boxZLo : Fin boxCount → ℝ
  boxZHi : Fin boxCount → Option ℝ
  boxBound : Fin boxCount → ℝ

def pieceSolidOf (lo : ℝ) (hi : Option ℝ) (zlo : ℝ) (zhi : Option ℝ) : Set Space :=
  {y | lo ≤ horizontalNorm y ∧ (∀ h, hi = some h → horizontalNorm y ≤ h) ∧ zlo ≤ y 2 ∧ (∀ h, zhi = some h → y 2 ≤ h)}

def chartSolid (L t₀ t₁ x₀ x₁ : ℝ) : Set Space :=
  {y | t₀ ≤ ‖y‖ / (‖y‖ + L) ∧ ‖y‖ / (‖y‖ + L) ≤ t₁ ∧ x₀ * ‖y‖ ≤ y 2 ∧ y 2 ≤ x₁ * ‖y‖}

namespace CellSumValues

variable (T : CellSumValues) (m : ℕ)

def pieceSolid (b : Fin T.pieceCount) : Set Space :=
  match T.pieceChart b with
  | some (t₀, t₁, x₀, x₁) => chartSolid T.chartScale t₀ t₁ x₀ x₁
  | none => pieceSolidOf (T.pieceRhoLo b) (T.pieceRhoHi b) (T.pieceZLo b) (T.pieceZHi b)

def baseData : CellSumData where
  pieceCount := T.pieceCount
  pieceRhoLo := T.pieceRhoLo
  pieceRhoHi := T.pieceRhoHi
  pieceZLo := T.pieceZLo
  pieceZHi := T.pieceZHi
  pieceSolid := T.pieceSolid
  pieceSup := T.pieceSup
  pieceMass := T.pieceMass
  boxCount := T.boxCount
  boxRhoLo := T.boxRhoLo
  boxRhoHi := T.boxRhoHi
  boxZLo := T.boxZLo
  boxZHi := T.boxZHi
  rule := fun _ _ _ => 0
  sectorLength := fun _ _ _ => 0
  boxBound := T.boxBound

def nearFactors : List ℝ := [1, 1 / 2, 1 / 4, 3 / 25, 3 / 50, 3 / 100]

def nearLength (a : Fin T.boxCount) (b : Fin T.pieceCount) (f : ℝ) : ℝ :=
  T.baseData.sectorConst m a b * (f * (2 * Real.pi / m))

def NearValid (a : Fin T.boxCount) (b : Fin T.pieceCount) (l : ℝ) : Prop :=
  0 < l ∧ 0 < T.baseData.sectorConst m a b ∧ (T.pieceRhoHi b).isSome ∧ (T.pieceZHi b).isSome

def nearValue (a : Fin T.boxCount) (b : Fin T.pieceCount) (mirrored : Bool) (l : ℝ) : ℝ :=
  ({ T.baseData with sectorLength := fun _ _ _ => l } : CellSumData).nearTerm m a b mirrored
    + T.baseData.sectorSum m a b mirrored 1

open Classical in
def bestNear (a : Fin T.boxCount) (b : Fin T.pieceCount) (mirrored : Bool) : Option ℝ :=
  nearFactors.foldl (fun acc f =>
    let l := T.nearLength m a b f
    if T.NearValid m a b l then
      match acc with
      | none => some l
      | some l' => if T.nearValue m a b mirrored l < T.nearValue m a b mirrored l' then some l else some l'
    else acc) none

open Classical in
def ruleOf (a : Fin T.boxCount) (b : Fin T.pieceCount) (mirrored : Bool) : Fin 3 :=
  let v₀ := T.baseData.sectorSum m a b mirrored 0
  let v₁ := kernelShell (T.pieceMass b) (T.pieceSup b) (T.baseData.sectorDist m a b mirrored 0)
  match T.bestNear m a b mirrored with
  | some l => if T.nearValue m a b mirrored l ≤ min v₀ v₁ then 2 else if v₁ ≤ v₀ then 1 else 0
  | none => if v₁ ≤ v₀ then 1 else 0

def lengthOf (a : Fin T.boxCount) (b : Fin T.pieceCount) (mirrored : Bool) : ℝ :=
  (T.bestNear m a b mirrored).getD 0

def toData : CellSumData :=
  { T.baseData with rule := T.ruleOf m, sectorLength := T.lengthOf m }

end CellSumValues

structure IsCellSumValues (m : ℕ) (T : CellSumValues) : Prop where
  order_even : Even m ∧ 4 ≤ m
  piece_box : ∀ b, 0 ≤ T.pieceRhoLo b ∧ (∀ h, T.pieceRhoHi b = some h → T.pieceRhoLo b ≤ h) ∧ 0 ≤ T.pieceZLo b ∧
    (∀ h, T.pieceZHi b = some h → T.pieceZLo b ≤ h)
  chart_scale : 0 < T.chartScale
  chart_box : ∀ b t₀ t₁ x₀ x₁, T.pieceChart b = some (t₀, t₁, x₀, x₁) → 0 ≤ x₀ ∧
    ∀ y ∈ chartSolid T.chartScale t₀ t₁ x₀ x₁, T.pieceRhoLo b ≤ horizontalNorm y ∧
      (∀ h, T.pieceRhoHi b = some h → horizontalNorm y ≤ h) ∧ T.pieceZLo b ≤ y 2 ∧ (∀ h, T.pieceZHi b = some h → y 2 ≤ h)
  sup_nonneg : ∀ b, 0 ≤ T.pieceSup b
  pieces_cover : ∀ y : Space, 0 ≤ y 2 → ∃ b, y ∈ T.pieceSolid b
  box_cover : ∀ ρ z : ℝ, 0 ≤ ρ → 0 ≤ z → ∃ a, T.boxRhoLo a ≤ ρ ∧ (∀ h, T.boxRhoHi a = some h → ρ ≤ h) ∧
    T.boxZLo a ≤ z ∧ (∀ h, T.boxZHi a = some h → z ≤ h)
  box_lower : ∀ a, 0 ≤ T.boxRhoLo a ∧ 0 ≤ T.boxZLo a

structure IsCellSumBounded (m : ℕ) (V : Space → ℝ) (T : CellSumValues) : Prop where
  sup_le : ∀ b, ∀ᵐ y ∂volume, y ∈ T.pieceSolid b → V y ≤ T.pieceSup b
  mass_le : ∀ b, (∫ y in T.pieceSolid b, V y) ≤ T.pieceMass b
  box_sum : ∀ a, (∑ b, ∑ mirrored : Bool, (T.toData m).pairTerm m a b mirrored) ≤ T.boxBound a

structure IsAdjointDualNumbers (α : ℝ) {k N : ℕ} (d : FracCertData k N) (j : Fin k) (p : Fin k → ℝ) (D : AdjointDual k) :
    Prop where
  pin_scale : ∀ l, 0 < D.pinScale l
  potentialScale_nonneg : 0 ≤ D.potentialScale
  dual_bound : l2Norm D.dualField ≤ D.dualBound
  potential_bound : Real.sqrt (∫ y, entrySq (D.potentialGrad y)) ≤ D.potentialBound
  flux_bound : Real.sqrt (∫ y, entrySq (D.fluxField y)) ≤ D.fluxBound
  inverseSquare_weight : harmonicWeightSqOn D.inverseSquareModes D.inverseSquarePart ≤
    ENNReal.ofReal (D.inverseSquareBound ^ 2)
  inverseSquareBound_nonneg : 0 ≤ D.inverseSquareBound
  shift_bound : ∀ i, Real.sqrt (∫ y, ‖D.shiftField i y‖ ^ 2 * ‖d.adjoint j p y‖ ^ 2) ≤ D.shiftBound i
  shiftGrad_bound : ∀ i, Real.sqrt (∫ y, ‖y‖ ^ 2 * ‖D.shiftGrad i y‖ ^ 2 * ‖d.adjoint j p y‖ ^ 2) ≤ D.shiftGradBound i

def phaseDerivField (P : ChartParams) (F : FieldData) (β : ℝ) (y : Space) : Space :=
  deriv (fun b => fieldOf P F b y) β

def phaseCurvField (P : ChartParams) (F : FieldData) (β : ℝ) (y : Space) : Space :=
  deriv (fun b => deriv (fun b' => fieldOf P F b' y) b) β

def ampField {k : ℕ} (D : ProfileData k) (step : Fin k → ℝ) (i : Fin k) (β : ℝ) (y : Space) : Space :=
  fieldOf D.chart (D.part (Pi.single i 1)) β y + step i • phaseDerivField D.chart (D.part 0) β y

def gradSq (f : Space → Space) (y : Space) : ℝ := ‖fderiv ℝ f y‖ ^ 2

def splitWidth {k : ℕ} (radius step : Fin k → ℝ) : ℝ := ∑ i, |step i| * radius i

structure AdjointNumbers (k : ℕ) where
  potentialScale : ℝ
  dualBound : ℝ
  potentialBound : ℝ
  fluxBound : ℝ
  inverseSquareBound : ℝ
  shiftBound : Fin k → ℝ
  shiftGradBound : Fin k → ℝ
  exactSet : Finset (Fin k)

section Choices

variable {k : ℕ} (P : ChartParams) (A : AuxData k) (ν : ℝ) (j : Fin k) (p : Fin k → ℝ)

open Classical in
def sharpTraceOf : Space → Space :=
  if h : ∃ L : Space → Space, IsWeakNegTraceOf (fun y => ν • A.adjointField P j p y + A.sharpField P ν j p y) L ∧
      MemLp (fun y => ‖y‖ • L y) 2 volume then h.choose else fun _ => 0

open Classical in
def pinSecondTraceOf (l : Fin k) : (Space → (Space →L[ℝ] Space →L[ℝ] Space)) × (Space → Space) :=
  if h : ∃ q : (Space → (Space →L[ℝ] Space →L[ℝ] Space)) × (Space → Space),
      AEStronglyMeasurable q.1 volume ∧ IsWeakSecondDerivOf (fun y => fderiv ℝ (A.pinPotentialField P l) y) q.1 ∧
      (∃ C : ℝ, ∀ᵐ y ∂volume, ‖q.1 y‖ ≤ C) ∧
      IsWeakNegTraceOf (A.pinPotentialField P l) q.2 ∧ AEStronglyMeasurable q.2 volume ∧
      (∃ C : ℝ, ∀ᵐ y ∂volume, ‖q.2 y‖ ≤ C) then h.choose else (fun _ => 0, fun _ => 0)

open Classical in
def dualTraceOf : Space → Space :=
  if h : ∃ L : Space → Space, IsWeakNegTraceOf (A.dualFieldOf P j p) L ∧ MemLp (fun y => ‖y‖ • L y) 2 volume
  then h.choose else fun _ => 0

open Classical in
def potentialTraceOf : Space → Space :=
  if h : ∃ L : Space → Space, IsWeakNegTraceOf (A.potentialFieldOf P j p) L ∧ MemLp (fun y => ‖y‖ • L y) 2 volume
  then h.choose else fun _ => 0

open Classical in
def fluxDivOf : Space → Space :=
  if h : ∃ Dv : Space → Space, IsWeakMatrixDivergenceOf (A.fluxFieldOf P j p) Dv ∧ MemLp (fun y => ‖y‖ • Dv y) 2 volume
  then h.choose else fun _ => 0

end Choices

def adjointDualCore {k : ℕ} (D : ProfileData k) (A : AuxData k) (ν : ℝ) (j : Fin k) (p : Fin k → ℝ)
    (nums : AdjointNumbers k) : AdjointDual k where
  adjointGrad := fun y => fderiv ℝ (A.adjointField D.chart j p) y
  adjointSecond := fun y => fderiv ℝ (fun z => fderiv ℝ (A.adjointField D.chart j p) z) y
  sharpTrace := sharpTraceOf D.chart A ν j p
  sharpGrad := fun y => fderiv ℝ (A.sharpField D.chart ν j p) y
  pinPotential := fun l => A.pinPotentialField D.chart l
  pinSecond := fun l => (pinSecondTraceOf D.chart A l).1
  pinTrace := fun l => (pinSecondTraceOf D.chart A l).2
  pinScale := A.pinScale
  pressure := A.adjointPressureField D.chart j p
  pressureGrad := fun y => gradientAt (A.adjointPressureField D.chart j p) y
  dualField := A.dualFieldOf D.chart j p
  dualGrad := fun y => fderiv ℝ (A.dualFieldOf D.chart j p) y
  dualTrace := dualTraceOf D.chart A j p
  potentialField := A.potentialFieldOf D.chart j p
  potentialGrad := fun y => fderiv ℝ (A.potentialFieldOf D.chart j p) y
  potentialTrace := potentialTraceOf D.chart A j p
  potentialScale := nums.potentialScale
  fluxField := A.fluxFieldOf D.chart j p
  fluxDiv := fluxDivOf D.chart A j p
  inverseSquarePart := fun _ => 0
  exactSet := nums.exactSet
  shiftField := fun i => amplitudeFieldAt D i p
  shiftGrad := fun i y => fderiv ℝ (amplitudeFieldAt D i p) y
  dualBound := nums.dualBound
  potentialBound := nums.potentialBound
  fluxBound := nums.fluxBound
  inverseSquareBound := nums.inverseSquareBound
  inverseSquareModes := ∅
  shiftBound := nums.shiftBound
  shiftGradBound := nums.shiftGradBound

open Classical in
def inverseSquareChoice (α : ℝ) {k N : ℕ} (D : ProfileData k) (d : FracCertData k N) (j : Fin k)
    (p : Fin k → ℝ) (Dd : AdjointDual k) : (Space → Space) × Finset ℤ :=
  if h : ∃ q : (Space → Space) × Finset ℤ, (∀ᵐ y ∂volume, q.1 y = inverseSquarePartOf α D d j p Dd y) ∧
      AEStronglyMeasurable q.1 volume ∧ MemLp (fun y => ‖y‖ • q.1 y) 2 volume ∧
      ∀ n ∉ q.2, ∀ ρ z : ℝ, angularMode (horizontalPart q.1) n ρ z = 0 ∧ angularMode (verticalPart q.1) n ρ z = 0
  then h.choose else (inverseSquarePartOf α D d j p Dd, ∅)

def adjointDualOf (α : ℝ) {k N : ℕ} (D : ProfileData k) (d : FracCertData k N) (A : AuxData k) (ν : ℝ)
    (j : Fin k) (p : Fin k → ℝ) (nums : AdjointNumbers k) : AdjointDual k :=
  { adjointDualCore D A ν j p nums with
    inverseSquarePart := (inverseSquareChoice α D d j p (adjointDualCore D A ν j p nums)).1
    inverseSquareModes := (inverseSquareChoice α D d j p (adjointDualCore D A ν j p nums)).2 }

structure CellEntry (M : CellMesh) (N k slots : ℕ) where
  meshCell : Fin M.cellCount
  scalars : CellScalars
  givenBases : CellBases
  baseDegree : ℕ
  classes : CellClasses
  rows : CellRows N slots k
  weights : WeightData
  strainScalar : ℝ
  lowConst : ℝ
  strainConst : ℝ
  meanConst : ℝ
  waveConst : ℝ
  devConst : Fin 4 → Fin classes.count → ℝ
  devSlope : Fin 4 → Fin classes.count → ℝ
  far : FarMajorantData
  rowDegree : ℕ
  systemMultiplier : Matrix (Fin N) (Fin N) ℝ
  systemReducer : Matrix (Fin rows.reducerCount) (Fin N) ℝ

namespace CellEntry

variable {M : CellMesh} {N k slots : ℕ} (r : CellEntry M N k slots)

def box : CellBox := M.box r.meshCell

def bases : CellBases := extendBases r.box r.baseDegree r.givenBases

end CellEntry

structure CellSystemData (k N : ℕ) (M : CellMesh) where
  split : CellSplit k N
  tree : Finite.TreeCertificate split.slots k
  spectral : Spectral.SpectralData
  exterior : Exterior.ExteriorData
  mesh : MeshData k N split
  cell : Fin split.cellCount → CellEntry M N k split.slots
  weightValue : ℝ
  exteriorStrain : ℝ
  exteriorMean : ℝ
  exteriorWave : ℝ
  strainOpBound : ℝ
  curlGradSums : CellSumValues
  curlGradKernel : ℝ
  curlSums : CellSumValues
  curlKernel : ℝ
  rateRowConst : ℝ
  centreSup : (Fin k → ℝ) → ℝ
  centreKernel : ℝ
  splitRange : ℝ
  splitStep : Fin k → ℝ
  ampSums : Fin k → CellSumValues
  ampKernel : Fin k → ℝ
  higherSums : (Fin k → ℕ) → CellSumValues
  higherKernel : (Fin k → ℕ) → ℝ
  curvSums : CellSumValues
  curvKernel : ℝ
  ampSup : Fin k → ℝ
  higherSup : (Fin k → ℕ) → ℝ
  curvSup : ℝ
  adjointKernel : Fin k → ℝ
  adjointSums : Fin k → (Fin k → ℕ) → CellSumValues
  adjointPartKernel : Fin k → (Fin k → ℕ) → ℝ
  adjointNumbers : Fin k → (Fin k → ℝ) → AdjointNumbers k

structure IsSystemInstance {k N : ℕ} (c : FracCellData k N) (D : ProfileData k) (A : AuxData k) (M : CellMesh)
    (RD : RowData M N) (X : CellSystemData k N M) : Prop where
  power_eq : D.power = 501 / 500
  weight_eq : c.weight = fun _ => X.weightValue
  weightMin_eq : c.weightMin = X.weightValue
  weightMax_eq : c.weightMax = X.weightValue
  weightValue_pos : 0 < X.weightValue
  exterior_radius : X.exterior.radius = boxRadius M.outerSize
  exterior_radiusMin : X.exterior.radiusMin = M.outerSize
  exterior_radiusMax : X.exterior.radiusMax = Real.sqrt 2 * M.outerSize
  exterior_strain : X.exterior.strainBound = fun y => X.exteriorStrain / ‖y‖ ^ 2
  exterior_mean : X.exterior.meanCurlGradBound = fun y => X.exteriorMean / ‖y‖ ^ 3
  exterior_wave : X.exterior.waveCurlGradBound = fun y => X.exteriorWave / ‖y‖ ^ 3
  exterior_split : X.exterior.splitLength = fun y => 2 * ‖y‖
  support_inside : D.chart.L0 * A.supportBreak / (1 - A.supportBreak) ≤ M.outerSize
  cell_solid : ∀ K₂, X.split.cell K₂ = (X.cell K₂).box.solid
  cell_bijective : Function.Bijective (fun K₂ => (X.cell K₂).meshCell)
  row_cell : ∀ a, (X.cell (X.split.rowCell a)).meshCell = RD.cell a
  moment_eq : ∀ x, X.split.moment x = X.mesh.canonicalMoment c x
  gauge_left : ∀ K₂, (X.mesh.coords K₂).gaugeLeft = X.mesh.canonicalLeft K₂
  gauge_right : ∀ K₂, (X.mesh.coords K₂).gaugeRight = X.mesh.canonicalRight K₂
  spectralBound_eq : c.spectralBound = X.spectral.blockSpectral
  block_eq : ∀ a, X.spectral.block (c.blockIndex a) = rowBlock M RD c.order a

structure IsBaseSystem (α : ℝ) {k N : ℕ} (d : FracCertData k N) : Prop where
  order_ge : 3 ≤ d.order
  coercivity_pos : 0 < d.coercivity
  coercivity_lt : d.coercivity < d.splitVisc
  pinWeight_pos : 0 < d.pinWeight
  rowMax_pos : 0 < d.rowMax
  multiplierScale_pos : 0 < d.multiplierScale
  radius_nonneg : ∀ j, 0 ≤ d.radius j
  slope_ne_zero : ∀ j, d.slope j ≠ 0
  ellipsoidRadius_nonneg : 0 ≤ d.ellipsoidRadius
  ellipsoid_le : ∀ j ∉ d.activeSet, d.ellipsoidRadius ≤ |d.slope j| * d.radius j
  frame_near : ∀ z : Fin k → ℝ, |∑ j, (d.frame *ᵥ z) j ^ 2 - ∑ j, z j ^ 2| ≤ d.frameDefect * ∑ j, z j ^ 2
  frameDefect_lt : d.frameDefect < 1
  pinGap_bound : ∑ l, ∫ y, entrySq (d.smoothPin l y - d.pin l y) ≤ d.pinGap ^ 2
  pinGap_nonneg : 0 ≤ d.pinGap
  losses_nonneg : 0 ≤ d.potLoss ∧ 0 ≤ d.rowLoss ∧ 0 ≤ d.pinLoss
  reduced_pos : 0 < d.reducedCoercivity
  reduced_le : d.reducedCoercivity ≤ d.coercivity - d.potLoss
  lowLoss_bound : ∀ κ₀ : ℝ, 0 < κ₀ →
    max (d.splitVisc - κ₀ ^ (2 * (α - 1))) 0 ≤ d.lowLoss * (1 + d.weightMin / κ₀ ^ 2)
  reducedGap_pos : 0 < d.reducedGap
  formScale_nonneg : 0 ≤ d.formScale
  formScale_bound : ∀ κ₀ : ℝ, 0 < κ₀ →
    1 ≤ d.formScale ^ 2 * (κ₀ ^ (2 * (α - 1)) - d.splitVisc + d.reducedCoercivity * (1 + d.weightMin / κ₀ ^ 2))
  splitBound_nonneg : 0 ≤ d.splitBound
  contraction_lt : d.contraction < 1
  productConst_nonneg : 0 ≤ d.productConst
  defect_norm : ∀ p ∈ box d.radius, projectedNorm (d.defect α p) ≤ d.defectBound
  defect_rows : ∀ p ∈ box d.radius, d.rowsModGrad (d.defect α p) ≤ d.defectRowBound
  size_ge : d.boundFn d.defectBound d.defectRowBound 0 ≤ d.sizeBound
  size_small : 4 * d.rowConst * d.productConst * d.sizeBound < 1
  adjointQuad_nonneg : ∀ j ∈ d.activeSet, ∀ p ∈ box d.radius, 0 ≤ d.adjointQuad j p
  active_inclusion : ∀ j ∈ d.activeSet, ∀ p ∈ box d.radius, ∀ p' ∈ d.testBox,
    d.adjointQuad j p * d.heldRadius ^ 2 + d.heldRadius * Real.sqrt ((d.adjointLocal j p + d.adjointSpread j p
      + vecNorm (d.adjointPin j p) * d.pinGap / Real.sqrt d.weightMin) ^ 2
      + vecNorm (d.adjointError j p) ^ 2 / d.multiplierScale ^ 2) + |d.adjustedMultiplier α p' j|
      ≤ |d.slope j| * d.radius j
  stiff_inclusion : ∀ p' ∈ d.testBox, Real.sqrt (1 + d.frameDefect) * d.heldRadius / d.multiplierScale +
    Real.sqrt (∑ j ∈ d.activeSetᶜ, ((d.frameᵀ *ᵥ d.multiplier p') j - d.slope j * p' j) ^ 2) ≤ d.ellipsoidRadius
  nontrivial : ∀ p ∈ box d.radius, d.heldRadius / Real.sqrt d.weightMin < Real.sqrt (∫ y, entrySq (d.gradProfile p y))

structure IsCellNumbers (α : ℝ) {k N : ℕ} (c : FracCellData k N) : Prop where
  innerWeight_nonneg : 0 ≤ c.innerWeight
  innerWeight_le : c.innerWeight ≤ c.splitVisc
  velocityLoss_bound : ∀ y, Real.sqrt (c.cellWeight y) * ‖c.velocityError y‖ ≤ c.velocityLoss
  actuatorGradLoss_bound : ∑ i, (∫ y, entrySq (c.actuatorGrad i y - c.modelActuatorGrad i y)) ≤ c.actuatorGradLoss ^ 2
  actuatorLoss_bound : ∑ i, c.toFracCertData.rows (fun y => c.actuator i y - c.modelActuator i y) ^ 2
    ≤ c.actuatorLoss ^ 2
  pinFieldLoss_bound : ∑ i, (∫ y, entrySq (c.pin i y - c.modelPinField i y)) ≤ c.pinFieldLoss ^ 2
  losses_nonneg' : 0 ≤ c.centreLoss ∧ 0 ≤ c.rateLoss ∧ 0 ≤ c.strainLoss ∧ 0 ≤ c.curlGradLoss ∧
    0 ≤ c.velocityLoss ∧ 0 ≤ c.curlLoss ∧ 0 ≤ c.actuatorGradLoss ∧ 0 ≤ c.actuatorLoss ∧ 0 ≤ c.pinFieldLoss
  potLoss_ge : c.centreLoss + (c.strainLoss + Real.sqrt (7 / 2) * c.curlGradLoss) / c.weightMin
    + c.actuatorGradLoss / (2 * c.multiplierScale * Real.sqrt c.weightMin) ≤ c.potLoss
  rowLoss_ge : Real.sqrt c.rowMax * c.centreLoss + c.rateLoss
    + (c.velocityLoss + c.curlLoss) / Real.sqrt c.weightMin + c.actuatorLoss / c.multiplierScale ≤ c.rowLoss
  pinLoss_ge : c.pinFieldLoss / Real.sqrt c.weightMin ≤ c.pinLoss
  rowWeight_block : ∀ a b, c.blockIndex a = c.blockIndex b → c.rowWeight a = c.rowWeight b
  baseCoef_nonneg : 0 ≤ c.baseCoef
  levelCoef_nonneg : ∀ i, 0 ≤ c.levelCoef i
  levelRate_pos : ∀ i, 0 < c.levelRate i
  cutoff_ge : c.splitVisc ^ (1 / (α - 1)) ≤ c.cutoff
  symbol_fit : ∀ x : ℝ, 0 < x → x ≤ c.cutoff → c.ratioSymbol α x ≤ c.levelSum x
  symbol_end : c.gapSymbol α c.cutoff ^ 2 / (c.gapSymbol α c.cutoff + c.reducedCoercivity) ≤ c.levelSum c.cutoff
  splitBound_ge : ∀ a, c.rowWeight a * (c.baseCoef + ∑ i, c.levelCoef i * c.spectralBound (c.blockIndex a) (c.levelRate i)
    + (α - 1) * c.tailConst * c.cutoff ^ ((α - 1) - 1 / 2) / (1 / 2 - (α - 1))) ≤ c.splitBound ^ 2

structure IsReducedLosses {k N : ℕ} (c : FracCellData k N) (D : ProfileData k) (A : AuxData k) (M : CellMesh)
    (RD : RowData M N) (X : CellSystemData k N M) : Prop where
  strain_opNorm : ∀ y, ‖c.strainError y‖ ≤ X.strainOpBound
  strain_le : X.strainOpBound ≤ c.strainLoss
  curlGrad_sums_bounded : IsCellSumBounded c.order (fun y => ‖c.curlGradError y‖ ^ 2) X.curlGradSums
  curlGrad_sums_values : IsCellSumValues c.order X.curlGradSums
  curlGrad_boxes : ∀ a, X.curlGradSums.boxBound a ≤ X.curlGradKernel
  curlGrad_le : Real.sqrt X.curlGradKernel ≤ c.curlGradLoss
  curl_sums_bounded : IsCellSumBounded c.order (fun y => c.cellWeight y * ‖c.curlError y‖ ^ 2) X.curlSums
  curl_sums_values : IsCellSumValues c.order X.curlSums
  curl_boxes : ∀ a, X.curlSums.boxBound a ≤ X.curlKernel
  curl_le : Real.sqrt X.curlKernel ≤ c.curlLoss
  turn_numbers : IsRowTurnNumbers c M RD X.rateRowConst
  rate_le : ∀ p ∈ box c.radius, |c.rotationRate p - c.modelRate| * ((c.order : ℝ) / ((c.order : ℝ) - 1))
    * X.rateRowConst ≤ c.rateLoss * Real.sqrt c.weightMin
  amp_sup : ∀ i, ∀ β, |β - D.phase 0| ≤ X.splitRange → ∀ y, ‖ampField D X.splitStep i β y‖ ≤ X.ampSup i
  higher_sup : ∀ μ ∈ D.index, 2 ≤ ∑ i, μ i → ∀ β, |β - D.phase 0| ≤ X.splitRange →
    ∀ y, ‖fieldOf D.chart (D.part μ) β y‖ ≤ X.higherSup μ
  curv_sup : ∀ β, |β - D.phase 0| ≤ X.splitRange → ∀ y, ‖phaseCurvField D.chart (D.part 0) β y‖ ≤ X.curvSup
  centreSup_eq : ∀ p, X.centreSup p = ∑ i, c.radius i * X.ampSup i
      + ∑ μ ∈ D.index.filter (fun μ => 2 ≤ ∑ i, μ i), (∏ i, c.radius i ^ μ i) * X.higherSup μ
      + splitWidth c.radius X.splitStep ^ 2 / 2 * X.curvSup
  split_step : ∀ i, X.splitStep i = -(2 * D.power * (D.chart.m : ℝ) * D.rateSlope i)
  split_width : splitWidth c.radius X.splitStep ≤ X.splitRange
  amp_index : ∀ i, Pi.single i 1 ∈ D.index
  amp_le_bound : ∀ i, ∀ β, |β - D.phase 0| ≤ X.splitRange →
    IsCellSumBounded c.order (gradSq (ampField D X.splitStep i β)) (X.ampSums i)
  amp_values : ∀ i, IsCellSumValues c.order (X.ampSums i)
  amp_boxes : ∀ i a, (X.ampSums i).boxBound a ≤ X.ampKernel i ^ 2
  higher_bounded : ∀ μ ∈ D.index, 2 ≤ ∑ i, μ i → ∀ β, |β - D.phase 0| ≤ X.splitRange →
    IsCellSumBounded c.order (gradSq (fieldOf D.chart (D.part μ) β)) (X.higherSums μ)
  higher_values : ∀ μ ∈ D.index, 2 ≤ ∑ i, μ i → IsCellSumValues c.order (X.higherSums μ)
  higher_boxes : ∀ μ ∈ D.index, 2 ≤ ∑ i, μ i → ∀ a, (X.higherSums μ).boxBound a ≤ X.higherKernel μ ^ 2
  curv_bounded : ∀ β, |β - D.phase 0| ≤ X.splitRange →
    IsCellSumBounded c.order (gradSq (phaseCurvField D.chart (D.part 0) β)) X.curvSums
  curv_values : IsCellSumValues c.order X.curvSums
  curv_boxes : ∀ a, X.curvSums.boxBound a ≤ X.curvKernel ^ 2
  split_kernels_nonneg : (∀ i, 0 ≤ X.ampKernel i) ∧ (∀ μ, 0 ≤ X.higherKernel μ) ∧ 0 ≤ X.curvKernel
  centreKernel_ge : ∑ i, c.radius i * X.ampKernel i
      + ∑ μ ∈ D.index.filter (fun μ => 2 ≤ ∑ i, μ i), (∏ i, c.radius i ^ μ i) * X.higherKernel μ
      + splitWidth c.radius X.splitStep ^ 2 / 2 * X.curvKernel ≤ X.centreKernel
  centreKernel_nonneg : 0 ≤ X.centreKernel
  centre_le : ∀ p ∈ box c.radius, X.centreSup p + X.centreKernel ≤ c.centreLoss * Real.sqrt c.weightMin
  productConst_ge : (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (27 / 256 : ℝ) ^ ((1 : ℝ) / 4) * c.weightMin ^ (-(3 : ℝ) / 4)
    ≤ c.productConst
  adjoint_width : splitWidth c.radius A.phaseSlope ≤ X.splitRange
  adjoint_bounded : ∀ j ∈ c.activeSet, ∀ γ ∈ (A.adjointFamily j).indices, ∀ β, |β - A.phase 0| ≤ X.splitRange →
    IsCellSumBounded c.order (fun y => ‖fieldOf D.chart ((A.adjointFamily j).coef γ) β y‖ ^ 2 / X.weightValue)
      (X.adjointSums j γ)
  adjoint_values : ∀ j ∈ c.activeSet, ∀ γ ∈ (A.adjointFamily j).indices, IsCellSumValues c.order (X.adjointSums j γ)
  adjoint_boxes : ∀ j ∈ c.activeSet, ∀ γ ∈ (A.adjointFamily j).indices, ∀ a,
    (X.adjointSums j γ).boxBound a ≤ X.adjointPartKernel j γ ^ 2
  adjointPartKernel_nonneg : ∀ j γ, 0 ≤ X.adjointPartKernel j γ
  adjointKernel_ge : ∀ j ∈ c.activeSet,
    ∑ γ ∈ (A.adjointFamily j).indices, multiPow γ c.radius * X.adjointPartKernel j γ ≤ Real.sqrt (X.adjointKernel j)
  adjointKernel_nonneg : ∀ j, 0 ≤ X.adjointKernel j
  adjointQuad_ge : ∀ j ∈ c.activeSet, ∀ p ∈ box c.radius,
    Real.sqrt (X.adjointKernel j) / Real.sqrt c.weightMin ≤ c.adjointQuad j p
  adjoint_numbers : ∀ j ∈ c.activeSet, ∀ p ∈ box c.radius, IsAdjointDualNumbers (501 / 500) c.toFracCertData j p
    (adjointDualOf (501 / 500) D c.toFracCertData A c.splitVisc j p (X.adjointNumbers j p))
  adjointLocal_ge : ∀ j ∈ c.activeSet, ∀ p ∈ box c.radius,
    Real.sqrt ((X.adjointNumbers j p).dualBound ^ 2 + ((X.adjointNumbers j p).potentialScale * (X.adjointNumbers j p).potentialBound
      + (X.adjointNumbers j p).fluxBound + (X.adjointNumbers j p).inverseSquareBound
      + ∑ i ∈ Finset.univ \ (X.adjointNumbers j p).exactSet,
          |p i| * ((X.adjointNumbers j p).shiftBound i + 2 * (X.adjointNumbers j p).shiftGradBound i)) ^ 2
        / c.weightMin) ≤ c.adjointLocal j p
  adjointSpread_ge : ∀ j ∈ c.activeSet, ∀ p ∈ box c.radius,
    l2Norm (fun y => lowPowerAt ((501 / 500 : ℝ) - 1) (c.adjoint j p) y - (c.splitVisc • c.adjoint j p y + c.adjointSharp j p y))
      ≤ c.adjointSpread j p

structure IsExteriorSystem (α : ℝ) {k N : ℕ} (c : FracCellData k N) (M : CellMesh) (X : CellSystemData k N M) : Prop where
  innerWeight_ge : c.coercivity ≤ c.innerWeight
  innerWeight_le : c.innerWeight ≤ c.splitVisc
  consts_nonneg : 0 ≤ X.exteriorMean ∧ 0 ≤ X.exteriorWave
  strain_le : ∀ y ∉ c.cellRegion, ∀ u : Space, inner ℝ (c.centreStrain y u) u ≤ X.exterior.strainBound y * ‖u‖ ^ 2
  curlGrad_le : ∀ y ∉ c.cellRegion, ‖c.centreCurlGrad y‖ ≤ X.exterior.meanCurlGradBound y + X.exterior.waveCurlGradBound y
  coef_lower : ∀ y ∉ c.cellRegion, X.exterior.coefLower ≤ ExteriorData.gradientCoef c X.exterior α y
  wave_bound : ∀ y ∉ c.cellRegion,
    ‖y‖ ^ 2 * ((traceFreeConst / 2) * X.exterior.waveCurlGradBound y / X.exterior.splitLength y) ≤ X.exterior.weightedWave
  mean_bound : ∀ y ∉ c.cellRegion, ‖y‖ * (traceFreeConst * X.exterior.meanCurlGradBound y) ≤ X.exterior.weightedMean
  exterior_test : 4 * X.exterior.weightedWave + 2 * X.exterior.weightedMean ≤ X.exterior.coefLower

structure IsSpectralSystem {k N : ℕ} (c : FracCellData k N) (sd : Spectral.SpectralData) : Prop where
  block_geometry : ∀ a, (sd.block (c.blockIndex a)).innerRadius < (sd.block (c.blockIndex a)).outerRadius ∧
    (sd.block (c.blockIndex a)).lowerHeight < (sd.block (c.blockIndex a)).upperHeight ∧
    0 ≤ (sd.block (c.blockIndex a)).lowerHeight ∧ 1 ≤ (sd.block (c.blockIndex a)).degree
  off_axis : ∀ a, (sd.block (c.blockIndex a)).onAxis = false → 0 < (sd.block (c.blockIndex a)).innerRadius
  on_axis : ∀ a, (sd.block (c.blockIndex a)).onAxis = true →
    (sd.block (c.blockIndex a)).innerRadius = 0 ∧ (sd.block (c.blockIndex a)).mode = 0 ∧
    24 ≤ c.cutoff * ((sd.block (c.blockIndex a)).outerRadius - (sd.block (c.blockIndex a)).innerRadius) ^ 2
  blocks_apart : ∀ a b, c.blockIndex a ≠ c.blockIndex b →
    volume (⋃ s, cellSolid (sd.block (c.blockIndex a)) s ∩ ⋃ s, cellSolid (sd.block (c.blockIndex b)) s) = 0 ∨
    ((sd.block (c.blockIndex a)).innerRadius = (sd.block (c.blockIndex b)).innerRadius ∧
      (sd.block (c.blockIndex a)).outerRadius = (sd.block (c.blockIndex b)).outerRadius ∧
      (sd.block (c.blockIndex a)).lowerHeight = (sd.block (c.blockIndex b)).lowerHeight ∧
      (sd.block (c.blockIndex a)).upperHeight = (sd.block (c.blockIndex b)).upperHeight ∧
      (sd.block (c.blockIndex a)).mode ≠ (sd.block (c.blockIndex b)).mode)
  axis_gradient : ∀ a, (sd.block (c.blockIndex a)).onAxis = true →
    AxisGradientBound (sd.block (c.blockIndex a)).degree (sd.axisGradient (sd.block (c.blockIndex a)).degree)
  cutoff_pos : 0 < c.cutoff
  tail_le : ∀ a, sd.tailFormula c.cutoff (c.blockIndex a) ≤ c.tailConst

structure IsSpectralBounds (sd : Spectral.SpectralData) : Prop where
  interval_bounded : ∀ q, ∀ e ∈ sd.intervalCerts q, IntervalCertificate q e.1 e.2
  axis_bounded : ∀ q, ∀ e ∈ sd.axisCerts q, AxisCertificate q e.1 e.2 (sd.axisCutoff q e)

structure IsSplitSystem {k N : ℕ} (c : FracCellData k N) (S : CellSplit k N) : Prop where
  kappa_slot_injective : Function.Injective S.kappaSlot
  kappa_slot_free : ∀ i j, S.freeMap (S.kappaSlot i) j = 0

structure IsTreeSystem {k N : ℕ} (c : FracCellData k N) (M : CellMesh) (X : CellSystemData k N M) : Prop where
  tree : Finite.IsTreeCertificate X.tree
  cells_match : ∃ e : X.tree.Cell ≃ Fin X.split.cellCount ⊕ Fin X.split.delayCount,
    ∀ K, X.tree.cellForm K = Sum.elim X.split.cellMatrix X.split.delayForm (e K)
  global_eq : X.tree.globalForm = X.split.globalMatrix c

def systemWeight {M : CellMesh} {N : ℕ} (RD : RowData M N) (a : Fin N) : ℝ :=
  if RD.harmonic a = 0 then 1 else 2

def systemScale {k N : ℕ} (c : FracCellData k N) {M : CellMesh} (RD : RowData M N) (a : Fin N) : ℝ :=
  Real.sqrt c.splitVisc / systemWeight RD a

def testMultiplierOf {k N : ℕ} (c : FracCellData k N) {M : CellMesh} (RD : RowData M N) {slots : ℕ}
    (r : CellEntry M N k slots) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (systemScale c RD) * r.systemMultiplier * Matrix.diagonal (systemScale c RD)

def testReducerOf {k N : ℕ} (c : FracCellData k N) {M : CellMesh} (RD : RowData M N) {slots : ℕ}
    (r : CellEntry M N k slots) : Matrix (Fin r.rows.reducerCount) (Fin N) ℝ :=
  r.systemReducer * Matrix.diagonal (fun a => (systemScale c RD a)⁻¹)

def multiplierLHS {k N : ℕ} (c : FracCellData k N) {M : CellMesh} {slots : ℕ} (r : CellEntry M N k slots)
    (μ : Fin N → ℝ) : ℝ :=
  (∑ a ∈ r.rows.rowSet, μ a ^ 2 / (4 * Real.pi * c.rowWeight a)) + (∑ a ∈ r.rows.rowSet, r.rows.classRowWeight a * μ a ^ 2)
    + CellScalars.rowSquare c r.box r.scalars r.rows r.bases μ (fun _ _ => True)
    + CellScalars.rowSquareUpTo c r.box r.scalars r.bases r.rows r.rowDegree μ / (1 - r.rows.farShare)

structure IsCellSystemFacts (α : ℝ) {k N : ℕ} (c : FracCellData k N) (M : CellMesh) (MD : ModelData M k)
    (RD : RowData M N) (Sp : CellSplit k N) (K₂ : Fin Sp.cellCount) (r : CellEntry M N k Sp.slots)
    (C : CellCoords k Sp.slots) : Prop where
  rows_instance : IsRowsInstance c M RD r.meshCell r.rows
  weight_form : IsWeightForm c r.box r.scalars r.weights
  local_zero : ∀ n ∉ r.scalars.resolved, ∀ p, r.scalars.localMatrix n p = 0
  resolved_tests : IsResolvedTests α c r.scalars r.weights r.strainScalar r.lowConst
  strain_const : r.scalars.strainBound = fun _ => r.strainConst
  mean_const : r.scalars.meanGradBound = fun _ => r.meanConst
  wave_const : r.scalars.waveGradBound = fun _ => r.waveConst
  dev_affine : ∀ i p,
    r.classes.strainDev i p = r.devConst 0 i + r.devSlope 0 i * CellScalars.rHat r.box p ∧
    r.classes.gradDev i p = r.devConst 1 i + r.devSlope 1 i * CellScalars.rHat r.box p ∧
    r.classes.velocityDev i p = r.devConst 2 i + r.devSlope 2 i * CellScalars.rHat r.box p ∧
    r.classes.curlDev i p = r.devConst 3 i + r.devSlope 3 i * CellScalars.rHat r.box p
  weight_tests : IsWeightTests α c r.box r.scalars r.weights
  axis_resolved_test : r.box.IsAxis → r.weights.J = 0
  degrees : 3 ≤ r.scalars.degLow ∧ r.scalars.degLow + 2 ≤ r.scalars.degHigh ∧ r.scalars.degHigh + 1 ≤ r.scalars.degNear
  row_degree : RD.degree + 2 ≤ r.scalars.degHigh
  model_degree : MD.columnDegree + 1 ≤ r.scalars.degNear
  row_poly_degree : RD.degree + MD.degree + 2 ≤ r.rowDegree
  grad_consts_nonneg : 0 ≤ r.meanConst ∧ 0 ≤ r.waveConst
  given_bases : IsGivenBases r.box r.baseDegree r.givenBases
  strain_le : ∀ p ∈ Set.Ioo r.box.r₁ r.box.r₂ ×ˢ Set.Ioo r.box.z₁ r.box.z₂, p.1 ≠ 0 → ∀ θ : ℝ, ∀ u : Space,
    inner ℝ (c.modelStrain (cylPoint p.1 θ p.2) u) u ≤ r.strainConst * ‖u‖ ^ 2
  mean_le : ∀ p ∈ Set.Ioo r.box.r₁ r.box.r₂ ×ˢ Set.Ioo r.box.z₁ r.box.z₂, p.1 ≠ 0 →
    OpBound (modeMat c.order 0 c.modelCurlGrad p.1 p.2) r.meanConst
  wave_le : ∀ p ∈ Set.Ioo r.box.r₁ r.box.r₂ ×ˢ Set.Ioo r.box.z₁ r.box.z₂, p.1 ≠ 0 → ∀ θ : ℝ,
    OpBound (fun a b => (frameMat θ (c.modelCurlGrad (cylPoint p.1 θ p.2)) a b : ℂ)
      - modeMat c.order 0 c.modelCurlGrad p.1 p.2 a b) r.waveConst
  class_bounds : ∀ i, ∀ p ∈ Set.Ioo r.box.r₁ r.box.r₂ ×ˢ Set.Ioo r.box.z₁ r.box.z₂, p.1 ≠ 0 → ∀ θ : ℝ,
    OpBound (classField c.order (r.classes.modes i) c.modelStrain p θ) (r.classes.strainDev i p) ∧
    OpBound (classField c.order (r.classes.modes i) c.modelCurlGrad p θ) (r.classes.gradDev i p) ∧
    vecSq (classVec c.order (r.classes.modes i) c.modelVelocity p θ) ≤ r.classes.velocityDev i p ^ 2 ∧
    vecSq (classVec c.order (r.classes.modes i) c.modelCurl p θ) ≤ r.classes.curlDev i p ^ 2
  harmonics_in_yModes : ∀ β : Fin (MD.harmonicCount + 1), (β : ℤ) ∈ r.rows.yModes ∧ -(β : ℤ) ∈ r.rows.yModes
  yModes_contain : r.scalars.resolved ∪ r.scalars.band ⊆ r.rows.yModes
  row_mode_resolved : ∀ a ∈ r.rows.rowSet, r.rows.rowModeOf a ∈ r.scalars.resolved
  class_modes_symm : ∀ i n, n ∈ r.classes.modes i ↔ -n ∈ r.classes.modes i
  class_disjoint : ∀ i j, i ≠ j → Disjoint (r.classes.modes i) (r.classes.modes j)
  class_cover_test : ∀ n ∈ r.scalars.resolved, ∀ n' ∉ r.scalars.resolved ∪ r.scalars.band,
    ∀ β : Fin (MD.harmonicCount + 1), (β : ℕ) ≤ MD.harmonicsOf r.meshCell →
      (n - n' = (β : ℤ) ∨ n - n' = -(β : ℤ)) → ∃ i, n - n' ∈ r.classes.modes i
  class_resolved : ∀ i, r.classes.resolvedPart i ⊆ r.scalars.resolved
  class_resolved_cover : ∀ i, ∀ n ∈ r.scalars.resolved,
    (∃ n' ∉ r.scalars.resolved ∪ r.scalars.band, n - n' ∈ r.classes.modes i) → n ∈ r.classes.resolvedPart i
  class_weights_pos : ∀ i, 0 < r.classes.shareWeight i ∧ 0 < r.classes.rowWeight i
  class_devs_nonneg : ∀ i p, 0 ≤ r.classes.strainDev i p ∧ 0 ≤ r.classes.gradDev i p ∧
    0 ≤ r.classes.velocityDev i p ∧ 0 ≤ r.classes.curlDev i p
  penalty_ge : ∀ p ∈ r.box.rect,
    (∑ i, (1 / 2) * Exterior.traceFreeConst * r.classes.gradDev i p * r.scalars.splitLength / r.classes.shareWeight i)
      ≤ r.scalars.penaltyStrain ∧
    (∑ i, (r.classes.strainDev i p / r.classes.shareWeight i + 2 * r.classes.rowWeight i * r.classes.velocityDev i p ^ 2))
      ≤ r.scalars.penaltyCurl ∧
    (∑ i, ((1 / 2) * Exterior.traceFreeConst * r.classes.gradDev i p / (r.scalars.splitLength * r.classes.shareWeight i)
      + 2 * r.classes.rowWeight i * r.classes.curlDev i p ^ 2)) ≤ r.scalars.penaltyVelocity
  farShare_mem : 0 < r.rows.farShare ∧ r.rows.farShare < 1
  rowSet_blocks : ∀ a b, RD.cell a = RD.cell b → RD.harmonic a = RD.harmonic b →
    (a ∈ r.rows.rowSet ↔ b ∈ r.rows.rowSet)
  multiplier_of_test : r.rows.multiplierMatrix = RD.mix * testMultiplierOf c RD r * RD.mix.transpose
  reducer_of_test : r.rows.reducer = testReducerOf c RD r * RD.mix⁻¹
  system_multiplier_symm : r.systemMultiplier.IsSymm
  system_multiplier_rows : ∀ a b, (a ∉ r.rows.rowSet ∨ b ∉ r.rows.rowSet) → r.systemMultiplier a b = 0
  classRowWeight_eq : ∀ a ∈ r.rows.rowSet, r.rows.classRowWeight a =
    ∑ i, if r.rows.rowModeOf a ∈ r.classes.resolvedPart i then 1 / (4 * Real.pi * r.classes.rowWeight i) else 0
  test_multiplier_bound : ∀ μ : Fin N → ℝ, (∀ a ∉ r.rows.rowSet, μ a = 0) →
    multiplierLHS c r ((RD.mix.transpose)⁻¹ *ᵥ μ) ≤ μ ⬝ᵥ (testMultiplierOf c RD r *ᵥ μ)
  far_share_pos : 0 < r.far.share
  far_turnBound_nonneg : 0 ≤ r.far.turnBound
  far_turn_ge : 1 / ((((r.weights.J + 1 : ℕ) : ℝ) * c.order) - 1) ≤ r.far.turnBound
  far_floors_pos : 0 < r.far.strainFloor ∧ 0 < r.far.velocityFloor
  far_floor_tests : IsFarFloorTests c r.box r.scalars r.weights r.far
  far_strainWeight_ge : (if r.scalars.band = ∅ then 1 else 1 + r.far.share) / r.far.strainFloor ≤ r.far.strainWeight
  far_resolvedVelocityWeight_ge : 1 / r.far.velocityFloor ≤ r.far.resolvedVelocityWeight
  far_bandVelocityWeight_ge : r.scalars.band ≠ ∅ →
    (1 + 1 / r.far.share) * r.far.turnBound ^ 2 / r.far.strainFloor ≤ r.far.bandVelocityWeight
  far_strain_columns : IsTailColumnBound r.box r.bases r.scalars.degNear (CellScalars.strainGroupFamily c r.box r.scalars r.far)
  far_velocity_columns : IsTailColumnBound r.box r.bases r.scalars.degNear (CellScalars.velocityGroupFamily c r.box r.scalars r.far)
  far_band_columns : r.scalars.band ≠ ∅ →
    IsTailColumnBound r.box r.bases r.scalars.degNear (CellScalars.bandGroupFamily c r.box r.scalars r.far)
  far_support_contains : ∀ n ∈ r.scalars.resolved, ∀ (a : Fin 3) (comp : Fin 4) (j l : ℕ), j ≤ r.scalars.degHigh →
    l ≤ r.scalars.degHigh → (n, a, comp, j, l) ∈ r.rows.farSupport
  far_kernel_dominates : ∀ u : (ℤ × Fin 3 × Fin 4 × ℕ × ℕ) ⊕ (Fin k ⊕ Fin k) → ℂ,
    CellScalars.farMajorantForm c r.box r.scalars r.far u
      ≤ (∑ i ∈ r.rows.farSupport.disjSum Finset.univ, ∑ i' ∈ r.rows.farSupport.disjSum Finset.univ,
          (starRingEnd ℂ) (u i) * r.rows.farKernel i i' * u i').re
  system_reducer_bound : ∀ w : Fin r.rows.reducerCount → ℝ,
    (r.systemReducer.transpose *ᵥ w) ⬝ᵥ (r.systemMultiplier *ᵥ (r.systemReducer.transpose *ᵥ w)) ≤ ∑ i, w i ^ 2
  given_symm : C.given.IsSymm
  layout_valid : IsPressureLayout c r.box r.scalars r.bases C.layout
  param_valid : IsCellParam C.layout C.param C.selection
  param_conj_closed : ∀ d, (d ∈ C.param.skeleton ↔ C.layout.conjDatum d ∈ C.param.skeleton) ∧
    (d ∈ C.param.solvedSet ↔ C.layout.conjDatum d ∈ C.param.solvedSet)
  row_side_degree : RD.degree ≤ C.layout.degSide
  skeleton_free : ∀ j i, ∑ l, C.Tmap j l * Sp.freeMap l i = 0
  far_low : r.rows.farSupport ⊆ lowSupport r.scalars
  matrix_embedding : ∀ w : Fin Sp.slots ⊕ Fin k → ℝ,
    quadValue (Sp.cellMatrix K₂) w ≤
      4 * Real.pi * c.splitVisc * quadValue C.given (C.restrictState c.splitVisc Sp.kappaSlot w)
  given_le_exact : ∀ (s : Fin (systemSkeletonCoords C.layout C.param).card → ℝ)
    (ξ : Fin (systemInteriorCoords C.layout C.param).card → ℝ) (κ' ζ' : Fin k → ℝ),
    quadValue C.given (Sum.elim s (Sum.elim κ' ζ')) ≤
      quadValue ((C.formula c r.box r.scalars r.bases r.classes r.rows α).exactFormula c r.box r.bases r.rows)
        (Sum.elim (fun i => expandedCoords C.layout C.param c.splitVisc s ξ (Sum.inl i))
          (Sum.elim (fun j => expandedCoords C.layout C.param c.splitVisc s ξ (Sum.inr j)) (Sum.elim κ' ζ')))

structure CellSystemCondition {k N : ℕ} (c : FracCellData k N) (D : ProfileData k) (A : AuxData k) (M : CellMesh)
    (MD : ModelData M k) (RD : RowData M N) (X : CellSystemData k N M) : Prop where
  given : IsGivenData c D A M MD RD
  inst : IsSystemInstance c D A M RD X
  base : IsBaseSystem (501 / 500) c.toFracCertData
  numbers : IsCellNumbers (501 / 500) c
  losses : IsReducedLosses c D A M RD X
  exterior : IsExteriorSystem (501 / 500) c M X
  spectral : IsSpectralSystem c X.spectral
  spectral_bounds : IsSpectralBounds X.spectral
  split : IsSplitSystem c X.split
  mesh : IsMeshData (501 / 500) c X.split X.mesh
  tree : IsTreeSystem c M X
  cells : ∀ K₂, IsCellSystemFacts (501 / 500) c M MD RD X.split K₂ (X.cell K₂) (X.mesh.coords K₂)

end CellSystem

end CellCert

end Breakdown

end
end
end

/- Breakdown.FracCell.Defs -/
section

open scoped ContDiff ENNReal
open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

open SteadyCert

def curlGradSq (H : Space →L[ℝ] Space →L[ℝ] Space) : ℝ :=
  ∑ i : Fin 3, ∑ a : Fin 3, (∑ j : Fin 3, ∑ l : Fin 3, permSign i j l * H (unitVector a) (unitVector j) l) ^ 2

def fullSecondSq (H : Space →L[ℝ] Space →L[ℝ] Space) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, ‖H (unitVector a) (unitVector b)‖ ^ 2

def jForm (S Gm Dv : Space →L[ℝ] Space) (v : Space) : ℝ :=
  -inner ℝ (curlOf Dv) (S (curlOf Dv)) +
    ∑ i : Fin 3, ∑ l : Fin 3,
      (-(∑ j : Fin 3, permSign i l j * (Gm v) j) + (1 / 2 : ℝ) * ∑ j : Fin 3, ∑ q : Fin 3, permSign i j q * v q * entry Gm l j)
        * entry Dv i l

def smoothingForm (lam : ℝ) (φ : Space → Space) : ℝ :=
  sInf {r | ∃ (ψ : Space → Space) (Dψ : Space → (Space →L[ℝ] Space)), MemLp ψ 2 volume ∧
    AEStronglyMeasurable Dψ volume ∧ Integrable (fun y => entrySq (Dψ y)) ∧ IsWeakGradientOf ψ Dψ ∧
    r = (∫ y, ‖φ y - ψ y‖ ^ 2) + (1 / lam) * ∫ y, entrySq (Dψ y)}

namespace FracCellData

variable {k N : ℕ} (c : FracCellData k N)

def modelFieldOf (α : ℝ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (κ : Fin k → ℝ) (y : Space) : Space :=
  driftField α c.modelRate v G y - c.splitVisc • secondTrace (H y) + crossVec (curlOf (G y)) (c.modelVelocity y)
    + crossVec (c.modelCurl y) (v y) + ∑ i, κ i • c.modelActuator i y

def formOf (α : ℝ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (κ : Fin k → ℝ) : ℝ :=
  c.coercivity * weightedEnergy c.weight G H
    + (c.innerWeight - c.coercivity) * (∫ y, fullSecondSq (H y))
    + (c.splitVisc - c.innerWeight) * (∫ y, curlGradSq (H y))
    + (∫ y, ((1 - 3 / (4 * α) - c.curlWeight) * ‖curlOf (G y)‖ ^ 2
        + (c.curlWeight - c.coercivity * c.weight y) * entrySq (G y)))
    + (∫ y, jForm (c.modelStrain y) (c.modelCurlGrad y) (G y) (v y))
    + ∑ i, κ i * (∫ y, entryInner (G y) (c.modelActuatorGrad i y))

def pinOf (G : Space → (Space →L[ℝ] Space)) (i : Fin k) : ℝ := pinValue (c.modelPinField i) G

def quadForm (α : ℝ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (κ : Fin k → ℝ) (Q : Space → Space) : ℝ :=
  c.formOf α v G H κ - c.coercivity * weightedEnergy c.weight G H
    + c.toFracCertData.rows (fun y => c.modelFieldOf α v G H κ y + Q y) ^ 2
    + c.pinWeight * ∑ i, c.pinOf G i ^ 2 - c.coercivity * c.multiplierScale ^ 2 * ∑ i, κ i ^ 2

open Classical in
def chosenGrad (m : ℕ) (v : Space → Space) : Space → (Space →L[ℝ] Space) :=
  if h : ∃ G H, IsSecondOrderField m v G H then h.choose else fun _ => 0

open Classical in
def chosenSecond (m : ℕ) (v : Space → Space) : Space → (Space →L[ℝ] Space →L[ℝ] Space) :=
  if h : ∃ G H, IsSecondOrderField m v G H then h.choose_spec.choose else fun _ => 0

def toCertData (α : ℝ) : FracCertData k N :=
  { c.toFracCertData with
    modelForm := fun _ v κ => c.formOf α v (chosenGrad c.order v) (chosenSecond c.order v) κ
    modelField := fun _ v κ => c.modelFieldOf α v (chosenGrad c.order v) (chosenSecond c.order v) κ
    modelPin := fun _ v i => c.pinOf (chosenGrad c.order v) i }

end FracCellData

structure IsFracCertBase (α : ℝ) {k N : ℕ} (d : FracCertData k N) : Prop where
  order_ge : 3 ≤ d.order
  coercivity_pos : 0 < d.coercivity
  coercivity_lt : d.coercivity < d.splitVisc
  pinWeight_pos : 0 < d.pinWeight
  rowMax_pos : 0 < d.rowMax
  multiplierScale_pos : 0 < d.multiplierScale
  weight_measurable : Measurable d.weight
  weightMin_pos : 0 < d.weightMin
  weight_lower : ∀ y, d.weightMin ≤ d.weight y
  weight_upper : ∀ y, d.weight y ≤ d.weightMax
  weight_class : IsClassScalar d.order d.weight
  radius_nonneg : ∀ j, 0 ≤ d.radius j
  slope_ne_zero : ∀ j, d.slope j ≠ 0
  ellipsoidRadius_nonneg : 0 ≤ d.ellipsoidRadius
  ellipsoid_le : ∀ j ∉ d.activeSet, d.ellipsoidRadius ≤ |d.slope j| * d.radius j
  frame_near : ∀ z : Fin k → ℝ, |∑ j, (d.frame *ᵥ z) j ^ 2 - ∑ j, z j ^ 2| ≤ d.frameDefect * ∑ j, z j ^ 2
  frameDefect_lt : d.frameDefect < 1
  rotationRate_continuous : ContinuousOn d.rotationRate (box d.radius)
  multiplier_continuous : ContinuousOn d.multiplier (box d.radius)
  profile_smooth : ∀ p ∈ box d.radius, ContDiff ℝ 1 (d.profile p)
  profile_second : ∀ p ∈ box d.radius, IsWeakSecondDerivOf (d.gradProfile p) (d.profileSecond p) ∧
    AEStronglyMeasurable (d.profileSecond p) volume
  profile_divergence : ∀ p ∈ box d.radius, ∀ y, divergenceAt (d.profile p) y = 0
  profile_class : ∀ p ∈ box d.radius, IsClassField d.order (d.profile p)
  profile_bounds : ∃ C : ℝ, ∀ p ∈ box d.radius, ∀ y,
    ‖d.profile p y‖ ≤ C * (1 + ‖y‖) ^ (-(1 : ℝ)) ∧ ‖d.gradProfile p y‖ ≤ C * (1 + ‖y‖) ^ (-(2 : ℝ)) ∧
      (∀ᵐ z ∂volume, ‖d.profileSecond p z‖ ≤ C * (1 + ‖z‖) ^ (-(3 : ℝ)))
  profile_drift : ∀ p ∈ box d.radius,
    MemLp (driftField α (d.rotationRate p) (d.profile p) (d.gradProfile p)) 2 volume
  profile_power : ∀ p ∈ box d.radius, IsWeakFractionalPower α (d.profile p) (d.profilePower p)
  profile_continuous : ∀ p ∈ box d.radius, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ p' ∈ box d.radius,
    dist p' p < δ → ∫ y, entrySq (d.gradProfile p' y - d.gradProfile p y) < ε
  actuator_two : ∀ i, MemLp (d.actuator i) 2 volume
  actuator_class : ∀ i, IsClassField d.order (d.actuator i)
  pin_measurable : ∀ i, AEStronglyMeasurable (d.pin i) volume ∧ AEStronglyMeasurable (d.smoothPin i) volume
  pin_two : ∀ i, Integrable (fun y => entrySq (d.pin i y)) ∧ Integrable (fun y => entrySq (d.smoothPin i y))
  pinGap_bound : ∑ l, ∫ y, entrySq (d.smoothPin l y - d.pin l y) ≤ d.pinGap ^ 2
  pinGap_nonneg : 0 ≤ d.pinGap
  row_two : ∀ a, MemLp (d.row a) 2 volume
  row_orthonormal : ∀ a b, l2Pair (d.row a) (d.row b) = if a = b then 1 else 0
  row_support : ∀ a, ∃ R : ℝ, ∀ y, R < ‖y‖ → d.row a y = 0
  row_class : ∀ a, IsClassField d.order (d.row a)
  rowWeight_pos : ∀ a, 0 < d.rowWeight a
  rowWeight_le : ∀ a, d.rowWeight a ≤ d.rowMax
  losses_nonneg : 0 ≤ d.potLoss ∧ 0 ≤ d.rowLoss ∧ 0 ≤ d.pinLoss
  reduced_pos : 0 < d.reducedCoercivity
  reduced_le : d.reducedCoercivity ≤ d.coercivity - d.potLoss
  lowLoss_bound : ∀ κ₀ : ℝ, 0 < κ₀ →
    max (d.splitVisc - κ₀ ^ (2 * (α - 1))) 0 ≤ d.lowLoss * (1 + d.weightMin / κ₀ ^ 2)
  reducedGap_pos : 0 < d.reducedGap
  formScale_nonneg : 0 ≤ d.formScale
  formScale_bound : ∀ κ₀ : ℝ, 0 < κ₀ →
    1 ≤ d.formScale ^ 2 * (κ₀ ^ (2 * (α - 1)) - d.splitVisc + d.reducedCoercivity * (1 + d.weightMin / κ₀ ^ 2))
  splitBound_nonneg : 0 ≤ d.splitBound
  contraction_lt : d.contraction < 1
  productConst_nonneg : 0 ≤ d.productConst
  productConst_bound : ∀ u Gu Hu, IsSecondOrderField d.order u Gu Hu → ∀ w Gw Hw, IsSecondOrderField d.order w Gw Hw →
    l2Norm (symProduct u Gu w Gw) ≤ d.productConst * Real.sqrt (d.energy Gu Hu) * Real.sqrt (d.energy Gw Hw)
  defect_norm : ∀ p ∈ box d.radius, projectedNorm (d.defect α p) ≤ d.defectBound
  defect_rows : ∀ p ∈ box d.radius, d.rowsModGrad (d.defect α p) ≤ d.defectRowBound
  size_ge : d.boundFn d.defectBound d.defectRowBound 0 ≤ d.sizeBound
  size_small : 4 * d.rowConst * d.productConst * d.sizeBound < 1
  adjoint_solenoidal : ∀ j ∈ d.activeSet, ∀ p ∈ box d.radius, IsSolenoidalL2 (d.adjoint j p) ∧
    IsClassField d.order (d.adjoint j p) ∧ MemLp (d.adjointSharp j p) 2 volume
  adjoint_local : ∀ j ∈ d.activeSet, ∀ p ∈ box d.radius, ∀ v G H, IsSecondOrderField d.order v G H → ∀ P,
    IsWeakFractionalPower α v P → MemLp (driftField α (d.rotationRate p) v G) 2 volume →
      |l2Pair (d.localField α p v G H 0) (d.adjoint j p) + l2Pair (negSecondTrace H) (d.adjointSharp j p)
        - ∑ l, d.adjointPin j p l * pinValue (d.smoothPin l) G| ≤ d.adjointLocal j p * Real.sqrt (d.energy G H)
  adjoint_spread : ∀ j ∈ d.activeSet, ∀ p ∈ box d.radius, ∀ v G H, IsSecondOrderField d.order v G H → ∀ P,
    IsWeakFractionalPower α v P →
      |l2Pair (d.splitField P H) (d.adjoint j p) - l2Pair (negSecondTrace H) (d.adjointSharp j p)|
        ≤ d.adjointSpread j p * Real.sqrt (d.energy G H)
  adjointQuad_nonneg : ∀ j ∈ d.activeSet, ∀ p ∈ box d.radius, 0 ≤ d.adjointQuad j p
  adjoint_quad : ∀ j ∈ d.activeSet, ∀ p ∈ box d.radius, ∀ u G H, IsSecondOrderField d.order u G H →
    |l2Pair (fun y => G y (u y)) (d.adjoint j p)| ≤ d.adjointQuad j p * d.energy G H
  active_inclusion : ∀ j ∈ d.activeSet, ∀ p ∈ box d.radius, ∀ p' ∈ d.testBox,
    d.adjointQuad j p * d.heldRadius ^ 2 + d.heldRadius * Real.sqrt ((d.adjointLocal j p + d.adjointSpread j p
      + vecNorm (d.adjointPin j p) * d.pinGap / Real.sqrt d.weightMin) ^ 2
      + vecNorm (d.adjointError j p) ^ 2 / d.multiplierScale ^ 2) + |d.adjustedMultiplier α p' j|
      ≤ |d.slope j| * d.radius j
  stiff_inclusion : ∀ p' ∈ d.testBox, Real.sqrt (1 + d.frameDefect) * d.heldRadius / d.multiplierScale +
    Real.sqrt (∑ j ∈ d.activeSetᶜ, ((d.frameᵀ *ᵥ d.multiplier p') j - d.slope j * p' j) ^ 2) ≤ d.ellipsoidRadius
  nontrivial : ∀ p ∈ box d.radius, d.heldRadius / Real.sqrt d.weightMin < Real.sqrt (∫ y, entrySq (d.gradProfile p y))

structure IsFracCell (α : ℝ) {k N : ℕ} (c : FracCellData k N) : Prop where
  base : IsFracCertBase α c.toFracCertData
  innerWeight_nonneg : 0 ≤ c.innerWeight
  innerWeight_le : c.innerWeight ≤ c.splitVisc
  cellRegion_measurable : MeasurableSet c.cellRegion
  cellRegion_bounded : Bornology.IsBounded c.cellRegion
  cellRegion_class : ∀ y ∈ c.cellRegion, turnStep c.order y ∈ c.cellRegion ∧ mirror y ∈ c.cellRegion
  cellWeight_measurable : Measurable c.cellWeight
  cellWeight_nonneg : ∀ y, 0 ≤ c.cellWeight y
  cellWeight_le : ∀ y, c.cellWeight y ≤ c.rowMax
  cellWeight_support : ∀ y ∉ c.cellRegion, c.cellWeight y = 0
  rows_dominated : ∀ F : Space → Space, MemLp F 2 volume →
    c.toFracCertData.rows F ^ 2 ≤ ∫ y, c.cellWeight y * ‖F y‖ ^ 2
  row_in_cells : ∀ a, ∀ y ∉ c.cellRegion, c.row a y = 0
  centre_smooth : ContDiff ℝ 1 c.centre
  centre_second : IsWeakSecondDerivOf c.centreGrad c.centreSecond ∧ AEStronglyMeasurable c.centreSecond volume
  centre_divergence : ∀ y, divergenceAt c.centre y = 0
  centre_class : IsClassField c.order c.centre
  centre_bounds : ∃ C : ℝ, ∀ y, ‖c.centre y‖ ≤ C * (1 + ‖y‖) ^ (-(1 : ℝ)) ∧
    ‖c.centreGrad y‖ ≤ C * (1 + ‖y‖) ^ (-(2 : ℝ)) ∧ ‖c.centreSecond y‖ ≤ C * (1 + ‖y‖) ^ (-(3 : ℝ))
  model_measurable : AEStronglyMeasurable c.modelVelocity volume ∧ AEStronglyMeasurable c.modelCurl volume ∧
    AEStronglyMeasurable c.modelStrain volume ∧ AEStronglyMeasurable c.modelCurlGrad volume
  model_bounded : ∃ C : ℝ, ∀ y ∈ c.cellRegion, ‖c.modelVelocity y‖ ≤ C ∧ ‖c.modelCurl y‖ ≤ C ∧
    ‖c.modelStrain y‖ ≤ C ∧ ‖c.modelCurlGrad y‖ ≤ C
  model_in_cells : ∀ y ∉ c.cellRegion, c.modelVelocity y = 0 ∧ c.modelCurl y = 0
  model_outside : ∀ y ∉ c.cellRegion, c.modelStrain y = c.centreStrain y ∧ c.modelCurlGrad y = c.centreCurlGrad y
  modelStrain_symmetric : ∀ y (u w : Space), inner ℝ (c.modelStrain y u) w = inner ℝ u (c.modelStrain y w)
  modelCurlGrad_trace : ∀ y, ∑ i : Fin 3, entry (c.modelCurlGrad y) i i = 0
  modelActuator_data : ∀ i, MemLp (c.modelActuator i) 2 volume ∧ ∀ y ∉ c.cellRegion, c.modelActuator i y = 0
  modelActuatorGrad_data : ∀ i, AEStronglyMeasurable (c.modelActuatorGrad i) volume ∧
    Integrable (fun y => entrySq (c.modelActuatorGrad i y)) ∧ ∀ y ∉ c.cellRegion, c.modelActuatorGrad i y = 0
  modelPin_data : ∀ i, AEStronglyMeasurable (c.modelPinField i) volume ∧
    Integrable (fun y => entrySq (c.modelPinField i y)) ∧ ∀ y ∉ c.cellRegion, c.modelPinField i y = 0
  actuator_gradient : ∀ i, IsWeakGradientOf (c.actuator i) (c.actuatorGrad i) ∧
    AEStronglyMeasurable (c.actuatorGrad i) volume ∧ Integrable (fun y => entrySq (c.actuatorGrad i y))
  actuator_in_cells : ∀ i, ∀ y ∉ c.cellRegion, c.actuator i y = 0
  pin_in_cells : ∀ i, ∀ y ∉ c.cellRegion, c.pin i y = 0
  form_nonneg : ∀ v G H, IsSecondOrderField c.order v G H → ∀ κ : Fin k → ℝ, ∀ Q, IsGradientField Q →
    IsClassField c.order Q → 0 ≤ c.quadForm α v G H κ Q
  centreLoss_bound : ∀ p ∈ box c.radius, ∀ v G H, IsSecondOrderField c.order v G H →
    l2Norm (fun y => (2 : ℝ) • symProduct (fun z => c.profile p z - c.centre z)
      (fun z => c.gradProfile p z - c.centreGrad z) v G y) ≤ c.centreLoss * Real.sqrt (c.energy G H)
  rateLoss_bound : ∀ p ∈ box c.radius, ∀ v G H, IsSecondOrderField c.order v G H →
    c.toFracCertData.rows (fun y => (c.rotationRate p - c.modelRate) • (G y (axialTurn y) - axialTurn (v y)))
      ≤ c.rateLoss * Real.sqrt (c.energy G H)
  strainLoss_bound : ∀ y (u : Space), inner ℝ u (c.strainError y u) ≤ c.strainLoss * ‖u‖ ^ 2
  curlGradLoss_bound : ∀ v G H, IsSecondOrderField c.order v G H →
    Real.sqrt (∫ y, ‖c.curlGradError y‖ ^ 2 * ‖v y‖ ^ 2) ≤ c.curlGradLoss * Real.sqrt (∫ y, entrySq (G y))
  velocityLoss_bound : ∀ y, Real.sqrt (c.cellWeight y) * ‖c.velocityError y‖ ≤ c.velocityLoss
  curlLoss_bound : ∀ v G H, IsSecondOrderField c.order v G H →
    Real.sqrt (∫ y, c.cellWeight y * ‖c.curlError y‖ ^ 2 * ‖v y‖ ^ 2) ≤ c.curlLoss * Real.sqrt (∫ y, entrySq (G y))
  actuatorGradLoss_bound : ∑ i, (∫ y, entrySq (c.actuatorGrad i y - c.modelActuatorGrad i y)) ≤ c.actuatorGradLoss ^ 2
  actuatorLoss_bound : ∑ i, c.toFracCertData.rows (fun y => c.actuator i y - c.modelActuator i y) ^ 2
    ≤ c.actuatorLoss ^ 2
  pinFieldLoss_bound : ∑ i, (∫ y, entrySq (c.pin i y - c.modelPinField i y)) ≤ c.pinFieldLoss ^ 2
  losses_nonneg' : 0 ≤ c.centreLoss ∧ 0 ≤ c.rateLoss ∧ 0 ≤ c.strainLoss ∧ 0 ≤ c.curlGradLoss ∧
    0 ≤ c.velocityLoss ∧ 0 ≤ c.curlLoss ∧ 0 ≤ c.actuatorGradLoss ∧ 0 ≤ c.actuatorLoss ∧ 0 ≤ c.pinFieldLoss
  potLoss_ge : c.centreLoss + (c.strainLoss + Real.sqrt (7 / 2) * c.curlGradLoss) / c.weightMin
    + c.actuatorGradLoss / (2 * c.multiplierScale * Real.sqrt c.weightMin) ≤ c.potLoss
  rowLoss_ge : Real.sqrt c.rowMax * c.centreLoss + c.rateLoss
    + (c.velocityLoss + c.curlLoss) / Real.sqrt c.weightMin + c.actuatorLoss / c.multiplierScale ≤ c.rowLoss
  pinLoss_ge : c.pinFieldLoss / Real.sqrt c.weightMin ≤ c.pinLoss
  rowWeight_block : ∀ a b, c.blockIndex a = c.blockIndex b → c.rowWeight a = c.rowWeight b
  spectral_bound : ∀ lam : ℝ, 0 < lam → ∀ x : Fin N → ℝ,
    smoothingForm lam (fun y => ∑ b, x b • c.row b y) ≤ ∑ b, c.spectralBound (c.blockIndex b) lam * x b ^ 2
  baseCoef_nonneg : 0 ≤ c.baseCoef
  levelCoef_nonneg : ∀ i, 0 ≤ c.levelCoef i
  levelRate_pos : ∀ i, 0 < c.levelRate i
  cutoff_ge : c.splitVisc ^ (1 / (α - 1)) ≤ c.cutoff
  symbol_fit : ∀ x : ℝ, 0 < x → x ≤ c.cutoff → c.ratioSymbol α x ≤ c.levelSum x
  symbol_end : c.gapSymbol α c.cutoff ^ 2 / (c.gapSymbol α c.cutoff + c.reducedCoercivity) ≤ c.levelSum c.cutoff
  spectral_tail : ∀ a, ∀ lam : ℝ, c.cutoff ≤ lam → c.spectralBound (c.blockIndex a) lam ≤ c.tailConst * lam ^ (-(1 / 2 : ℝ))
  splitBound_ge : ∀ a, c.rowWeight a * (c.baseCoef + ∑ i, c.levelCoef i * c.spectralBound (c.blockIndex a) (c.levelRate i)
    + (α - 1) * c.tailConst * c.cutoff ^ ((α - 1) - 1 / 2) / (1 / 2 - (α - 1))) ≤ c.splitBound ^ 2

def FracCellCertificateHypothesis (α : ℝ) : Prop := ∃ (k N : ℕ) (c : FracCellData k N), IsFracCell α c

end CellCert

end Breakdown
end
end

/- Breakdown.FracCell.FiniteDefs -/
section

open Matrix

noncomputable section

namespace Breakdown.CellCert.Finite

def IsStateBound {V : Type*} {a b : ℕ} (Q : V → ℝ) (z₀ : V → Fin a → ℝ) (L : Matrix (Fin a) (Fin b) ℝ)
    (Ψ : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℝ) : Prop :=
  ∀ (x : V) (u : Fin b → ℝ), quadValue Ψ (Sum.elim (z₀ x + L *ᵥ u) u) ≤ Q x

namespace TreeCertificate

variable {a b : ℕ} (T : TreeCertificate a b)

end TreeCertificate

end Breakdown.CellCert.Finite
end
end

/- Breakdown.FracCell.AssemblyDefs -/
section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

namespace Assembly

open SteadyCert _root_.Breakdown.CellCert.Finite

def IsAdmissible {k N : ℕ} (c : FracCellData k N) (x : FieldTuple k) : Prop :=
  IsSecondOrderField c.order x.1 x.2.1 x.2.2.1 ∧ IsGradientField x.2.2.2.2 ∧ IsClassField c.order x.2.2.2.2

namespace CellSplit

variable {k N : ℕ} (c : FracCellData k N) (S : CellSplit k N)

def localDensity (α : ℝ) (x : FieldTuple k) (y : Space) : ℝ :=
  (c.innerWeight - c.coercivity) * fullSecondSq (x.2.2.1 y)
    + (c.splitVisc - c.innerWeight) * curlGradSq (x.2.2.1 y)
    + ((1 - 3 / (4 * α) - c.curlWeight) * ‖curlOf (x.2.1 y)‖ ^ 2
      + (c.curlWeight - c.coercivity * c.weight y) * entrySq (x.2.1 y))
    + jForm (c.modelStrain y) (c.modelCurlGrad y) (x.2.1 y) (x.1 y)
    + ∑ i, x.2.2.2.1 i * entryInner (x.2.1 y) (c.modelActuatorGrad i y)

def stateOf (x : FieldTuple k) (ζ : Fin k → ℝ) : Fin S.slots ⊕ Fin k → ℝ :=
  Sum.elim (S.moment x + S.freeMap *ᵥ ζ) ζ

def cellPart (α : ℝ) (K : Fin S.cellCount) (x : FieldTuple k) (ζ : Fin k → ℝ) : ℝ :=
  (∫ y in S.cell K, localDensity c α x y)
    + ∑ a ∈ Finset.univ.filter (fun a => S.rowCell a = K),
        c.rowWeight a * l2Pair (fun y => c.modelFieldOf α x.1 x.2.1 x.2.2.1 x.2.2.2.1 y + x.2.2.2.2 y) (c.row a) ^ 2
    + ∑ i, 2 * ζ i * ∫ y in S.cell K, entryInner (x.2.1 y) (c.modelPinField i y)

def exteriorPart (α : ℝ) (x : FieldTuple k) : ℝ :=
  ∫ y in (⋃ K, S.cell K)ᶜ, localDensity c α x y

structure IsCellSplit (α : ℝ) : Prop where
  cell_measurable : ∀ K, MeasurableSet (S.cell K)
  cells_apart : ∀ K L, K ≠ L → volume (S.cell K ∩ S.cell L) = 0
  cells_cover : (⋃ K, S.cell K) = c.cellRegion
  row_support : ∀ a, ∀ y ∉ S.cell (S.rowCell a), c.row a y = 0
  moment_zero : S.moment 0 = 0
  moment_additive : ∀ x x', IsAdmissible c x → IsAdmissible c x' → S.moment (x + x') = S.moment x + S.moment x'
  moment_homogeneous : ∀ (r : ℝ) x, IsAdmissible c x → S.moment (r • x) = r • S.moment x
  kappa_slot_injective : Function.Injective S.kappaSlot
  kappa_slot_value : ∀ x, IsAdmissible c x → ∀ i, S.moment x (S.kappaSlot i) = x.2.2.2.1 i
  kappa_slot_free : ∀ i j, S.freeMap (S.kappaSlot i) j = 0
  cell_bound : ∀ K, ∀ x, IsAdmissible c x → ∀ ζ : Fin k → ℝ,
    quadValue (S.cellMatrix K) (S.stateOf x ζ) ≤ S.cellPart c α K x ζ
  exterior_bound : ∀ x, IsAdmissible c x → 0 ≤ S.exteriorPart c α x
  delay_vanish : ∀ j, ∀ x, IsAdmissible c x → ∀ ζ : Fin k → ℝ, quadValue (S.delayForm j) (S.stateOf x ζ) = 0

end CellSplit

structure IsFormData (α : ℝ) {k N : ℕ} (c : FracCellData k N) : Prop where
  base : IsFracCertBase α c.toFracCertData
  cellRegion_bounded : Bornology.IsBounded c.cellRegion
  centre_bounds : ∃ C : ℝ, ∀ y, ‖c.centre y‖ ≤ C * (1 + ‖y‖) ^ (-(1 : ℝ)) ∧
    ‖c.centreGrad y‖ ≤ C * (1 + ‖y‖) ^ (-(2 : ℝ)) ∧ ‖c.centreSecond y‖ ≤ C * (1 + ‖y‖) ^ (-(3 : ℝ))
  model_measurable : AEStronglyMeasurable c.modelVelocity volume ∧ AEStronglyMeasurable c.modelCurl volume ∧
    AEStronglyMeasurable c.modelStrain volume ∧ AEStronglyMeasurable c.modelCurlGrad volume
  model_bounded : ∃ C : ℝ, ∀ y ∈ c.cellRegion, ‖c.modelVelocity y‖ ≤ C ∧ ‖c.modelCurl y‖ ≤ C ∧
    ‖c.modelStrain y‖ ≤ C ∧ ‖c.modelCurlGrad y‖ ≤ C
  model_outside : ∀ y ∉ c.cellRegion, c.modelStrain y = c.centreStrain y ∧ c.modelCurlGrad y = c.centreCurlGrad y
  modelActuatorGrad_data : ∀ i, AEStronglyMeasurable (c.modelActuatorGrad i) volume ∧
    Integrable (fun y => entrySq (c.modelActuatorGrad i y)) ∧ ∀ y ∉ c.cellRegion, c.modelActuatorGrad i y = 0
  modelPin_data : ∀ i, AEStronglyMeasurable (c.modelPinField i) volume ∧
    Integrable (fun y => entrySq (c.modelPinField i y)) ∧ ∀ y ∉ c.cellRegion, c.modelPinField i y = 0

end Assembly

end CellCert

end Breakdown
end
end

/- Breakdown.FracCell.ExteriorDefs -/
section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace Exterior

open SteadyCert Assembly

namespace ExteriorData

variable {k N : ℕ} (c : FracCellData k N) (e : ExteriorData)

end ExteriorData

structure IsExteriorData (α : ℝ) {k N : ℕ} (c : FracCellData k N) (e : ExteriorData) : Prop where
  radius_measurable : Measurable e.radius
  radiusMin_pos : 0 < e.radiusMin
  radius_between : ∀ y, e.radiusMin ≤ e.radius y ∧ e.radius y ≤ e.radiusMax
  radius_homogeneous : ∀ (t : ℝ) (y : Space), 0 < t → e.radius (t • y) = e.radius y
  exterior_eq : c.cellRegionᶜ =ᵐ[volume] {y : Space | e.radius y < ‖y‖}
  innerWeight_ge : c.coercivity ≤ c.innerWeight
  innerWeight_le : c.innerWeight ≤ c.splitVisc
  curlGrad_traceFree : ∀ y ∉ c.cellRegion, ∑ i : Fin 3, entry (c.centreCurlGrad y) i i = 0
  strainBound_measurable : Measurable e.strainBound
  strain_le : ∀ y ∉ c.cellRegion, ∀ u : Space, inner ℝ (c.centreStrain y u) u ≤ e.strainBound y * ‖u‖ ^ 2
  curlGrad_le : ∀ y ∉ c.cellRegion, ‖c.centreCurlGrad y‖ ≤ e.meanCurlGradBound y + e.waveCurlGradBound y
  meanCurlGradBound_nonneg : ∀ y, 0 ≤ e.meanCurlGradBound y
  waveCurlGradBound_nonneg : ∀ y, 0 ≤ e.waveCurlGradBound y
  splitLength_pos : ∀ y ∉ c.cellRegion, 0 < e.splitLength y
  splitLength_measurable : Measurable e.splitLength
  coef_lower : ∀ y ∉ c.cellRegion, e.coefLower ≤ ExteriorData.gradientCoef c e α y
  wave_bound : ∀ y ∉ c.cellRegion,
    ‖y‖ ^ 2 * ((traceFreeConst / 2) * e.waveCurlGradBound y / e.splitLength y) ≤ e.weightedWave
  mean_bound : ∀ y ∉ c.cellRegion, ‖y‖ * (traceFreeConst * e.meanCurlGradBound y) ≤ e.weightedMean
  exterior_test : 4 * e.weightedWave + 2 * e.weightedMean ≤ e.coefLower

end Exterior

end CellCert

end Breakdown
end
end

/- Breakdown.FracCell.CellDataDefs -/
section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly

namespace CellBox

variable (K : CellBox)

def measure : Measure (ℝ × ℝ) :=
  (volume.restrict K.rect).withDensity (fun p => ENNReal.ofReal (K.lineWeight p.1))

end CellBox

end CellAnalysis


namespace CellAnalysis

open SteadyCert Assembly

def polyFn (d d' : ℕ) : Set (ℝ × ℝ → ℂ) :=
  {P | ∃ c : Fin (d + 1) → Fin (d' + 1) → ℂ, ∀ p : ℝ × ℝ,
    P p = ∑ j, ∑ l, c j l * ((p.1 : ℂ) ^ (j : ℕ)) * ((p.2 : ℂ) ^ (l : ℕ))}

def scaledPolyFn (f : ℝ × ℝ → ℝ) (d d' : ℕ) : Set (ℝ × ℝ → ℂ) :=
  {P | ∃ P₀ ∈ polyFn d d', ∀ p, P p = (f p : ℂ) * P₀ p}

namespace CellBox

variable (K : CellBox)

def pairOn (m : ℝ × ℝ → ℝ) (F P : ℝ × ℝ → ℂ) : ℂ :=
  ∫ p in K.rect, (m p : ℂ) * F p * (starRingEnd ℂ) (P p)

def normSqOn (m : ℝ × ℝ → ℝ) (F : ℝ × ℝ → ℂ) : ℝ :=
  ∫ p in K.rect, m p * ‖F p‖ ^ 2

def testSupremum (m : ℝ × ℝ → ℝ) (V : Set (ℝ × ℝ → ℂ)) (g : ℝ × ℝ → ℂ) : ℝ :=
  sSup {t | ∃ P ∈ V, 0 < K.normSqOn m P ∧ t = ‖K.pairOn m g P‖ ^ 2 / K.normSqOn m P}

def lineWeightFn : ℝ × ℝ → ℝ := fun p => K.lineWeight p.1

open Classical in
def proj (d d' : ℕ) (F : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ :=
  if h : ∃ P ∈ polyFn d d', ∀ T ∈ polyFn d d', K.pairOn K.lineWeightFn (fun p => F p - P p) T = 0
  then h.choose else 0

def radialEnergy (Q q : ℕ) (F dF : ℝ × ℝ → ℂ) : ℝ :=
  K.innerRadius * K.normSqOn (fun p => K.lineWeight p.1 * (1 - K.refR p.1 ^ 2))
      (radialDeriv (K.proj Q Q F))
    + (if K.r₁ = 0 then 0 else
        K.testSupremum (fun p => (p.1 - K.r₁) * (1 - K.refR p.1 ^ 2)) (polyFn (Q - 2) Q) dF)
    + K.testSupremum (fun p => p.1) (scaledPolyFn K.lineWeightFn (Q - 1) q) (fun p => (K.refR p.1 : ℂ) * dF p)

def heightEnergy (Q q : ℕ) (F dF : ℝ × ℝ → ℂ) : ℝ :=
  K.innerRadius * K.normSqOn (fun p => K.lineWeight p.1 * (1 - K.refZ p.2 ^ 2))
      (heightDeriv (K.proj Q Q F))
    + (if K.r₁ = 0 then 0 else
        K.testSupremum (fun p => (p.1 - K.r₁) * (1 - K.refZ p.2 ^ 2)) (polyFn (Q - 1) (Q - 1)) dF)
    + K.testSupremum (fun p => p.1) (polyFn q Q) (fun p => (K.refZ p.2 : ℂ) * dF p)

def angularEnergy (Q : ℕ) (F : ℝ × ℝ → ℂ) : ℝ :=
  if K.r₁ = 0 then
    K.testSupremum (fun p => p.1) (scaledPolyFn (fun p => p.1) Q Q) (fun p => F p / (p.1 : ℂ))
  else
    K.r₂⁻¹ * K.normSqOn (fun _ => 1) (K.proj Q Q F)
      + K.testSupremum (fun p => (K.r₂ - p.1) / (p.1 * K.r₂)) (scaledPolyFn (fun p => p.1) (Q - 1) Q) F

end CellBox

end CellAnalysis


namespace CellAnalysis

open SteadyCert Assembly

def radialGradMode (m : ℕ) (n : ℤ) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (a b : Fin 3) (p : ℝ × ℝ) : ℂ :=
  modeThird m n H a b 0 p

def heightGradMode (m : ℕ) (n : ℤ) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (a b : Fin 3) (p : ℝ × ℝ) : ℂ :=
  modeThird m n H a b 2 p

def angularGradMode (m : ℕ) (n : ℤ) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (a b : Fin 3) (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) * modeThird m n H a b 1 p

def secondModeSq (m : ℕ) (n : ℤ) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (p : ℝ × ℝ) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ‖modeThird m n H a b c p‖ ^ 2

def curlGradModeSq (m : ℕ) (n : ℤ) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (p : ℝ × ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ c : Fin 3, ‖curlComp (fun a b => modeThird m n H a b c p) i‖ ^ 2

namespace CellBox

variable (K : CellBox)

def strainEnergy (m : ℕ) (n : ℤ) (Q q : ℕ) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3,
    (K.radialEnergy Q q (gradMode m n G a b) (radialGradMode m n H a b)
      + K.heightEnergy Q q (gradMode m n G a b) (heightGradMode m n H a b)
      + K.angularEnergy Q (angularGradMode m n H a b))

def vorticityEnergy (m : ℕ) (n : ℤ) (Q q : ℕ) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) : ℝ :=
  ∑ i : Fin 3,
    (K.radialEnergy Q q (fun p => curlComp (fun a b => gradMode m n G a b p) i)
        (fun p => curlComp (fun a b => radialGradMode m n H a b p) i)
      + K.heightEnergy Q q (fun p => curlComp (fun a b => gradMode m n G a b p) i)
        (fun p => curlComp (fun a b => heightGradMode m n H a b p) i)
      + K.angularEnergy Q (fun p => curlComp (fun a b => angularGradMode m n H a b p) i))

def tailGradWeight (Q : ℕ) (F dFr dFz : ℝ × ℝ → ℂ) : ℝ :=
  K.innerRadius *
    (K.normSqOn (fun p => K.lineWeight p.1 * (1 - K.refR p.1 ^ 2))
        (fun p => dFr p - radialDeriv (K.proj Q Q F) p)
      + K.normSqOn (fun p => K.lineWeight p.1 * (1 - K.refZ p.2 ^ 2))
        (fun p => dFz p - heightDeriv (K.proj Q Q F) p))

def tailNormSq (Q : ℕ) (F : ℝ × ℝ → ℂ) : ℝ :=
  K.normSqOn K.lineWeightFn (fun p => F p - K.proj Q Q F p)

end CellBox

end CellAnalysis


namespace CellAnalysis

open SteadyCert Assembly

namespace CellBox

variable (K : CellBox)

def fullGradWeight (dFr dFz : ℝ × ℝ → ℂ) : ℝ :=
  K.innerRadius *
    (K.normSqOn (fun p => K.lineWeight p.1 * (1 - K.refR p.1 ^ 2)) dFr
      + K.normSqOn (fun p => K.lineWeight p.1 * (1 - K.refZ p.2 ^ 2)) dFz)

open Classical in
def projR (d : ℕ) (F : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ := fun p =>
  if h : ∃ c : Fin (d + 1) → ℂ, ∀ t : Fin (d + 1),
      ∫ r in Set.Icc K.r₁ K.r₂, (K.lineWeight r : ℂ) *
        (F (r, p.2) - ∑ j, c j * (r : ℂ) ^ (j : ℕ)) * (starRingEnd ℂ) ((r : ℂ) ^ (t : ℕ)) = 0
  then ∑ j, h.choose j * (p.1 : ℂ) ^ (j : ℕ) else 0

def topPart (Q : ℕ) (sr sz : ℝ × ℝ → ℂ) : ℝ :=
  (K.normSqOn K.lineWeightFn (K.proj Q Q sr) - K.normSqOn K.lineWeightFn (K.proj (Q - 2) Q sr))
    + (K.normSqOn K.lineWeightFn (K.proj (Q - 1) Q sz) - K.normSqOn K.lineWeightFn (K.proj (Q - 1) (Q - 2) sz))

def velocityTail (Q : ℕ) (F : ℝ × ℝ → ℂ) : ℝ :=
  K.normSqOn (fun p => K.lineWeight p.1 * (1 - K.refR p.1 ^ 2))
      (radialDeriv (fun p => F p - K.projR (Q - 1) F p))
    + K.normSqOn (fun p => K.lineWeight p.1 * (1 - K.refZ p.2 ^ 2))
      (heightDeriv (fun p => K.projR (Q - 1) F p - K.proj (Q - 1) (Q - 1) F p))

end CellBox

def ResolvedEnergyStatement : Prop :=
  ∀ (K : CellBox), IsCellBox K → ∀ (m : ℕ) (Q q : ℕ), 3 ≤ q → q + 2 ≤ Q →
    ∀ (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)),
      IsSecondOrderField m v G H → ∀ n : ℤ, (K.IsAxis → n = 0) →
        K.strainEnergy m n Q q G H
            + ∑ a : Fin 3, ∑ b : Fin 3,
                (K.tailGradWeight Q (gradMode m n G a b) (radialGradMode m n H a b) (heightGradMode m n H a b)
                  + K.angularWeight n * K.tailNormSq Q (angularGradMode m n H a b))
          ≤ ∫ p in K.rect, p.1 * secondModeSq m n H p ∧
        K.vorticityEnergy m n Q q G H
            + ∑ i : Fin 3,
                (K.tailGradWeight Q (fun p => curlComp (fun a b => gradMode m n G a b p) i)
                    (fun p => curlComp (fun a b => radialGradMode m n H a b p) i)
                    (fun p => curlComp (fun a b => heightGradMode m n H a b p) i)
                  + K.angularWeight n * K.tailNormSq Q (fun p => curlComp (fun a b => angularGradMode m n H a b p) i))
          ≤ ∫ p in K.rect, p.1 * curlGradModeSq m n H p

def UnresolvedEnergyStatement : Prop :=
  ∀ (K : CellBox), IsCellBox K → ∀ (m : ℕ),
    ∀ (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)),
      IsSecondOrderField m v G H → ∀ n : ℤ,
        ∑ a : Fin 3, ∑ b : Fin 3,
            (K.fullGradWeight (radialGradMode m n H a b) (heightGradMode m n H a b)
              + K.angularWeight n * K.normSqOn K.lineWeightFn (angularGradMode m n H a b))
          ≤ ∫ p in K.rect, p.1 * secondModeSq m n H p

def VelocityTailStatement : Prop :=
  ∀ (K : CellBox), IsCellBox K → ∀ (m : ℕ) (Q : ℕ), 5 ≤ Q →
    ∀ (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)),
      IsSecondOrderField m v G H → ∀ n : ℤ, ∀ bn : ℝ, 0 ≤ bn →
        bn * ∑ a : Fin 3, K.velocityTail Q (fun p => modeVec m n v p.1 p.2 a)
          ≤ bn * ∑ a : Fin 3, K.topPart Q (gradMode m n G a 0) (gradMode m n G a 2)
            + bn * ∑ a : Fin 3, ∑ b : Fin 3, K.tailNormSq Q (gradMode m n G a b)

end CellAnalysis


namespace CellAnalysis

open SteadyCert Assembly

namespace CellBases

variable (B : CellBases)

end CellBases

def IsTraceFree (s : Fin 3 → Fin 3 → ℂ) : Prop := ∑ a : Fin 3, s a a = 0

def symSq (s : Fin 3 → Fin 3 → ℂ) : ℝ := ∑ a : Fin 3, ∑ b : Fin 3, ‖(s a b + s b a) / 2‖ ^ 2

def antiSq (s : Fin 3 → Fin 3 → ℂ) : ℝ := ∑ a : Fin 3, ∑ b : Fin 3, ‖(s a b - s b a) / 2‖ ^ 2

def sesqValue (A : Matrix (Fin 12) (Fin 12) ℂ) (U : Fin 12 → ℂ) : ℝ :=
  (∑ i, ∑ j, (starRingEnd ℂ) (U i) * A i j * U j).re

end CellAnalysis


namespace CellAnalysis

open SteadyCert Assembly

def turnVec (k : ℝ) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![(k : ℂ) * Complex.I * v 0 - v 1, (k : ℂ) * Complex.I * v 1 + v 0, (k : ℂ) * Complex.I * v 2]

def supremumLoss (lam g₀ g' ℓ : ℝ) (s : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℂ) : ℝ :=
  lam * curlSq s + Exterior.traceFreeConst * g₀ * Real.sqrt (sumSq s) * Real.sqrt (vecSq v)
    + (1 / 2) * Exterior.traceFreeConst * g' * (ℓ * sumSq s + vecSq v / ℓ)

namespace CellScalars

variable {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars)

def densityForm (α : ℝ) (p : ℝ × ℝ) (s : Fin 3 → Fin 3 → ℂ) : ℝ :=
  (1 - 3 / (4 * α) - c.curlWeight) * curlSq s + (c.curlWeight - c.coercivity * sampleWeight c p) * sumSq s

def pairLoss (n : ℤ) (p : ℝ × ℝ) (s : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℂ) : ℝ :=
  sesqValue (S.localMatrix n p) (pairVec s v)
    - supremumLoss (S.strainBound p) (S.meanGradBound p) (S.waveGradBound p) S.splitLength s v

def penalty (s : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℂ) : ℝ :=
  S.penaltyStrain * sumSq s + S.penaltyCurl * curlSq s + S.penaltyVelocity * vecSq v

end CellScalars

end CellAnalysis


namespace CellAnalysis

open SteadyCert Assembly

structure IsCellScalars (α : ℝ) {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) : Prop where
  resolved_symm : ∀ n, n ∈ S.resolved ↔ -n ∈ S.resolved
  band_symm : ∀ n, n ∈ S.band ↔ -n ∈ S.band
  zero_resolved : (0 : ℤ) ∈ S.resolved
  disjoint : Disjoint S.resolved S.band
  axis_resolved : K.IsAxis → S.resolved = {0}
  unresolved_large : ∀ n ∉ S.resolved, (3 : ℝ) ≤ modeNumber c.order n
  splitLength_pos : 0 < S.splitLength
  strain_le : ∀ p ∈ Set.Ioo K.r₁ K.r₂ ×ˢ Set.Ioo K.z₁ K.z₂, p.1 ≠ 0 → ∀ θ : ℝ, ∀ u : Space,
    inner ℝ (c.modelStrain (cylPoint p.1 θ p.2) u) u ≤ S.strainBound p * ‖u‖ ^ 2
  data_regular : (∀ n ∈ S.resolved, (∀ i j, Measurable (fun p => S.localMatrix n p i j)) ∧
      ∃ C : ℝ, ∀ p ∈ K.rect, ∀ i j, ‖S.localMatrix n p i j‖ ≤ C) ∧
    (Measurable S.strainBound ∧ ∃ C : ℝ, ∀ p ∈ K.rect, |S.strainBound p| ≤ C) ∧
    (Measurable S.meanGradBound ∧ ∃ C : ℝ, ∀ p ∈ K.rect, |S.meanGradBound p| ≤ C) ∧
    (Measurable S.waveGradBound ∧ ∃ C : ℝ, ∀ p ∈ K.rect, |S.waveGradBound p| ≤ C)
  grad_bounds_nonneg : ∀ p, 0 ≤ S.meanGradBound p ∧ 0 ≤ S.waveGradBound p
  energyWeight_pos : ∀ n, 0 < S.energyWeight n
  energyWeight_le : ∀ n, S.energyWeight n ≤ c.innerWeight - c.coercivity
  vorticityWeight_nonneg : ∀ n, 0 ≤ S.vorticityWeight n
  vorticityWeight_le : ∀ n, S.vorticityWeight n ≤ c.splitVisc - c.innerWeight
  weights_symm : ∀ n, S.energyWeight (-n) = S.energyWeight n ∧ S.vorticityWeight (-n) = S.vorticityWeight n ∧
    S.curlAbsorb (-n) = S.curlAbsorb n ∧ S.strainAbsorb (-n) = S.strainAbsorb n ∧
    S.velocityAbsorb (-n) = S.velocityAbsorb n ∧ S.tailShift (-n) = S.tailShift n
  localMatrix_selfAdjoint : ∀ n p, (S.localMatrix n p).IsHermitian
  localMatrix_le : ∀ n ∈ S.resolved, ∀ p ∈ K.rect, ∀ (s : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℂ),
    sesqValue (S.localMatrix n p) (pairVec s v) ≤ CellScalars.densityForm c α p s
  resolved_pointwise : ∀ n ∈ S.resolved, ∀ p ∈ K.rect, p.1 ≠ 0 → ∀ (s : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℂ), IsTraceFree s →
    0 ≤ CellScalars.rHat K p * CellScalars.pairLoss S n p s v + S.curlAbsorb n * curlSq s
      + S.strainAbsorb n * sumSq s + S.velocityAbsorb n * vecSq v
  unresolved_pointwise : ∀ n ∉ S.resolved, ∀ p ∈ K.rect, p.1 ≠ 0 → ∀ (s : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℂ), IsTraceFree s →
    turnVec (azimuth c.order n) v = (fun a => (p.1 : ℂ) * s a 1) →
    0 ≤ CellScalars.rHat K p * (CellScalars.densityForm c α p s
          - supremumLoss (S.strainBound p) (S.meanGradBound p) (S.waveGradBound p) S.splitLength s v
          - (if n ∈ S.band then 0 else S.penalty s v))
      + S.curlAbsorb n * curlSq s + S.strainAbsorb n * sumSq s
  tailShift_nonneg : ∀ n, 0 ≤ S.tailShift n
  tailShift_zero : ∀ n ∉ S.resolved, S.tailShift n = 0
  weightFloor_pos : 0 < S.weightFloor
  sym_weight : ∀ n j l, (n ∉ S.resolved ∨ S.degHigh < max j l) →
    S.weightFloor ≤ S.symWeight n j l ∧
      S.symWeight n j l ≤ S.energyWeight n * (CellScalars.tailLam K j l
        + CellBox.angularWeight K n * (max (modeNumber c.order n - 2) 0) ^ 2) - S.strainAbsorb n - S.tailShift n
  anti_weight : ∀ n j l, (n ∉ S.resolved ∨ S.degHigh < max j l) →
    S.weightFloor ≤ S.antiWeight n j l ∧
      S.antiWeight n j l ≤ (S.energyWeight n + 2 * S.vorticityWeight n) * (CellScalars.tailLam K j l
        + CellBox.angularWeight K n * (max (modeNumber c.order n - 1) 0) ^ 2)
        - 2 * S.curlAbsorb n - S.strainAbsorb n - S.tailShift n
  vel_weight : ∀ n ∈ S.resolved, ∀ j l, S.degHigh ≤ max j l →
    S.weightFloor ≤ S.velWeight n j l ∧
      S.velWeight n j l ≤ S.tailShift n * (if S.degHigh ≤ j then radialEigen K j else heightEigen K l)
        - S.velocityAbsorb n
  degrees : 3 ≤ S.degLow ∧ S.degLow + 2 ≤ S.degHigh ∧ S.degHigh + 1 ≤ S.degNear

end CellAnalysis


namespace CellAnalysis

open SteadyCert Assembly

namespace CellClasses

variable (Cl : CellClasses)

def classLoss (ℓ : ℝ) (i : Fin Cl.count) (p : ℝ × ℝ) (s : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℂ) : ℝ :=
  Cl.strainDev i p * curlSq s + (1 / 2) * Exterior.traceFreeConst * Cl.gradDev i p * (ℓ * sumSq s + vecSq v / ℓ)

end CellClasses

namespace CellBox

variable (K : CellBox)

def lowStrain (m : ℕ) (n : ℤ) (Q : ℕ) (G : Space → (Space →L[ℝ] Space)) (a b : Fin 3) : ℝ × ℝ → ℂ :=
  K.proj Q Q (gradMode m n G a b)

def lowVelocity (m : ℕ) (n : ℤ) (Q : ℕ) (v : Space → Space) (a : Fin 3) : ℝ × ℝ → ℂ :=
  K.proj (Q - 1) (Q - 1) (fun p => modeVec m n v p.1 p.2 a)

end CellBox

end CellAnalysis


namespace CellAnalysis

open SteadyCert Assembly

namespace CellBox

variable (K : CellBox)

def lowStrainAt (m : ℕ) (n : ℤ) (Q : ℕ) (G : Space → (Space →L[ℝ] Space)) (p : ℝ × ℝ) : Fin 3 → Fin 3 → ℂ :=
  fun a b => K.lowStrain m n Q G a b p

def lowVelocityAt (m : ℕ) (n : ℤ) (Q : ℕ) (v : Space → Space) (p : ℝ × ℝ) : Fin 3 → ℂ :=
  fun a => K.lowVelocity m n Q v a p

end CellBox

namespace CellScalars

variable {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (Cl : CellClasses)

def pairIntegrand (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (n n' : ℤ) (p : ℝ × ℝ) : ℂ :=
  waveForm (strainMode c (n - n') p) (curlGradMode c (n - n') p) (curlGradMode c (n' - n) p)
      (K.lowStrainAt c.order n S.degHigh G p) (K.lowVelocityAt c.order n S.degHigh v p)
      (K.lowStrainAt c.order n' S.degHigh G p) (K.lowVelocityAt c.order n' S.degHigh v p)
    + (if n = n' then (sesqValue (S.localMatrix n p)
        (pairVec (K.lowStrainAt c.order n S.degHigh G p) (K.lowVelocityAt c.order n S.degHigh v p)) : ℂ) else 0)

def localPairForm (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) : ℝ :=
  (∑ n ∈ S.resolved, ∑ n' ∈ S.resolved,
    ∫ p in K.rect, ((K.lineWeight p.1 * rHat K p : ℝ) : ℂ) * pairIntegrand c K S v G n n' p).re

open Classical in
def classTerm (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) : ℝ :=
  ∑ n ∈ S.resolved, ∑ i : Fin Cl.count,
    (if n ∈ Cl.resolvedPart i then Cl.shareWeight i *
      ∫ p in K.rect, p.1 * Cl.classLoss S.splitLength i p (K.lowStrainAt c.order n S.degHigh G p)
        (K.lowVelocityAt c.order n S.degHigh v p) else 0)

def energyTerm (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) : ℝ :=
  ∑ n ∈ S.resolved,
    (S.energyWeight n * K.strainEnergy c.order n S.degHigh S.degLow G H
      + S.vorticityWeight n * K.vorticityEnergy c.order n S.degHigh S.degLow G H
      - S.tailShift n * ∑ a : Fin 3, K.topPart S.degHigh (gradMode c.order n G a 0) (gradMode c.order n G a 2))

def linearTerm (κ ζ : Fin k → ℝ) (G : Space → (Space →L[ℝ] Space)) : ℝ :=
  2 * (∑ n ∈ S.resolved, ∑ i : Fin k,
      ∫ p in K.rect, ((K.lineWeight p.1 * rHat K p : ℝ) : ℂ) *
        (((κ i / 2 : ℝ) : ℂ) * entryPairing (K.lowStrainAt c.order n S.degHigh G p)
            (fun a b => modeMat c.order n (c.modelActuatorGrad i) p.1 p.2 a b)
          + ((ζ i : ℝ) : ℂ) * entryPairing (K.lowStrainAt c.order n S.degHigh G p)
            (fun a b => modeMat c.order n (c.modelPinField i) p.1 p.2 a b))).re

def localCellForm (κ ζ : Fin k → ℝ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) : ℝ :=
  energyTerm c K S G H - classTerm c K S Cl v G + localPairForm c K S v G + linearTerm c K S κ ζ G

end CellScalars

end CellAnalysis


namespace CellAnalysis

open SteadyCert Assembly

end CellAnalysis


namespace CellAnalysis

open SteadyCert Assembly

namespace CellScalars

variable {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars)

def yStrain (κ ζ : Fin k → ℝ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (n : ℤ) (p : ℝ × ℝ) :
    Fin 3 → Fin 3 → ℂ := fun a b =>
  ((rHat K p : ℝ) : ℂ) *
    ((if n ∈ S.resolved ∪ S.band then ∑ n' ∈ S.resolved, waveActionStrain (strainMode c (n - n') p) (curlGradMode c (n - n') p)
        (K.lowStrainAt c.order n' S.degHigh G p) (K.lowVelocityAt c.order n' S.degHigh v p) a b else 0)
      + (if n ∈ S.resolved then splitStrain (matAct (S.localMatrix n p)
          (pairVec (K.lowStrainAt c.order n S.degHigh G p) (K.lowVelocityAt c.order n S.degHigh v p))) a b else 0)
      + ∑ i : Fin k, (((κ i / 2 : ℝ) : ℂ) * modeMat c.order n (c.modelActuatorGrad i) p.1 p.2 a b
          + ((ζ i : ℝ) : ℂ) * modeMat c.order n (c.modelPinField i) p.1 p.2 a b))

def yVelocity (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (n : ℤ) (p : ℝ × ℝ) : Fin 3 → ℂ := fun b =>
  ((rHat K p : ℝ) : ℂ) *
    ((if n ∈ S.resolved ∪ S.band then ∑ n' ∈ S.resolved, waveActionVelocity (curlGradMode c (n' - n) p) (K.lowStrainAt c.order n' S.degHigh G p) b else 0)
      + (if n ∈ S.resolved then splitVelocity (matAct (S.localMatrix n p)
          (pairVec (K.lowStrainAt c.order n S.degHigh G p) (K.lowVelocityAt c.order n S.degHigh v p))) b else 0))

def yFolded (κ ζ : Fin k → ℝ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (n : ℤ) (p : ℝ × ℝ) :
    Fin 3 → Fin 3 → ℂ :=
  if n ∈ S.resolved then yStrain c K S κ ζ v G n p
  else foldVelocity (azimuth c.order n) p.1 (yStrain c K S κ ζ v G n p) (yVelocity c K S v G n p)

def symCoefSq (C : Fin 3 → Fin 3 → ℂ) : ℝ := symSq C

def weightedCoefSum (B : CellBases) (κ ζ : Fin k → ℝ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    {slots : ℕ} (R : CellRows N slots k) (sel : ℕ → ℕ → Prop) [DecidableRel sel] : ℝ :=
  (∑ n ∈ R.yModes, ∑ j ∈ Finset.range (S.degNear + 1), ∑ l ∈ Finset.range (S.degNear + 1),
    if sel j l ∧ (n ∉ S.resolved ∨ S.degHigh < max j l) then
      symSq (fun a b => B.coef K (fun p => yFolded c K S κ ζ v G n p a b) j l) / S.symWeight n j l
        + antiSq (fun a b => B.coef K (fun p => yFolded c K S κ ζ v G n p a b) j l) / S.antiWeight n j l
    else 0)
  + ∑ n ∈ S.resolved, ∑ j ∈ Finset.range (S.degNear + 1), ∑ l ∈ Finset.range (S.degNear + 1),
    if sel j l ∧ S.degHigh ≤ max j l then
      vecSq (fun a => B.coef K (fun p => yVelocity c K S v G n p a) j l) / S.velWeight n j l
    else 0

def nearWeighted (B : CellBases) (κ ζ : Fin k → ℝ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    {slots : ℕ} (R : CellRows N slots k) : ℝ :=
  weightedCoefSum c K S B κ ζ v G R (fun _ _ => True)

def farWeighted (B : CellBases) (κ ζ : Fin k → ℝ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    {slots : ℕ} (R : CellRows N slots k) : ℝ :=
  ∑' jl : ℕ × ℕ,
    (if S.degNear < max jl.1 jl.2 then
      (∑ n ∈ R.yModes, if (n ∉ S.resolved ∨ S.degHigh < max jl.1 jl.2) then
        symSq (fun a b => B.coef K (fun p => yFolded c K S κ ζ v G n p a b) jl.1 jl.2) / S.symWeight n jl.1 jl.2
          + antiSq (fun a b => B.coef K (fun p => yFolded c K S κ ζ v G n p a b) jl.1 jl.2) / S.antiWeight n jl.1 jl.2
        else 0)
      + ∑ n ∈ S.resolved,
          vecSq (fun a => B.coef K (fun p => yVelocity c K S v G n p a) jl.1 jl.2) / S.velWeight n jl.1 jl.2
    else 0)

end CellScalars

end CellAnalysis


namespace CellAnalysis

open SteadyCert Assembly

namespace CellScalars

variable {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars)

def mirrorSign (y : Space) (a : Fin 3) : ℝ := if cylHeight y < 0 ∧ a = 2 then -1 else 1

def lowVelocityField (v : Space → Space) (y : Space) : Space :=
  cartOfFrame (cylAngle y) (fun a => mirrorSign y a * (∑ n ∈ S.resolved,
    K.lowVelocity c.order n S.degHigh v a (cylRadius y, |cylHeight y|) *
      Complex.exp ((azimuth c.order n * cylAngle y : ℝ) * Complex.I)).re)

def lowGradField (G : Space → (Space →L[ℝ] Space)) (y : Space) : Space →L[ℝ] Space :=
  cartOpOfFrame (cylAngle y) (fun a b => mirrorSign y a * mirrorSign y b * (∑ n ∈ S.resolved,
    K.lowStrain c.order n S.degHigh G a b (cylRadius y, |cylHeight y|) *
      Complex.exp ((azimuth c.order n * cylAngle y : ℝ) * Complex.I)).re)

def highCouplingField (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (y : Space) : Space :=
  crossVec (curlOf (G y - lowGradField c K S G y)) (c.modelVelocity y)
    + crossVec (c.modelCurl y) (v y - lowVelocityField c K S v y)

variable {slots : ℕ} (R : CellRows N slots k)

def vecPair (x y : Fin 3 → ℂ) : ℂ := ∑ a : Fin 3, x a * (starRingEnd ℂ) (y a)

def rowYPair (B : CellBases) (κ ζ : Fin k → ℝ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (a : Fin N) : ℝ :=
  ((∑ n' ∈ S.resolved ∪ S.band, ∑ j ∈ Finset.range (S.degNear + 1), ∑ l ∈ Finset.range (S.degNear + 1),
    if (n' ∉ S.resolved ∨ S.degHigh < max j l) then
      sigmaWeightedPair (fun i q => B.coef K (fun p => rowCouplingFolded c K S R a n' p i q) j l)
        (fun i q => B.coef K (fun p => yFolded c K S κ ζ v G n' p i q) j l)
        (S.symWeight n' j l) (S.antiWeight n' j l)
    else 0)
  + ∑ n' ∈ S.resolved, ∑ j ∈ Finset.range (S.degNear + 1), ∑ l ∈ Finset.range (S.degNear + 1),
    if S.degHigh ≤ max j l then
      vecPair (fun i => B.coef K (fun p => yVelocity c K S v G n' p i) j l)
        (fun i => B.coef K (fun p => rowCouplingVelocity c K R a n' p i) j l) / (S.velWeight n' j l : ℂ)
    else 0).re

def rowSquareFar (B : CellBases) (μ : Fin N → ℝ) : ℝ :=
  ∑' jl : ℕ × ℕ, if S.degNear < max jl.1 jl.2 then
    (∑ n' ∈ S.resolved ∪ S.band,
      (sigmaWeightedPair
        (fun i q => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => rowCouplingFolded c K S R a n' p i q) jl.1 jl.2)
        (fun i q => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => rowCouplingFolded c K S R a n' p i q) jl.1 jl.2)
        (S.symWeight n' jl.1 jl.2) (S.antiWeight n' jl.1 jl.2)).re)
    + ∑ n' ∈ S.resolved,
      vecSq (fun i => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => rowCouplingVelocity c K R a n' p i) jl.1 jl.2)
        / S.velWeight n' jl.1 jl.2
  else 0

def lowRowValue (α : ℝ) (x : FieldTuple k) (a : Fin N) : ℝ :=
  (l2Pair (fun y => c.modelFieldOf α x.1 x.2.1 x.2.2.1 x.2.2.2.1 y + x.2.2.2.2 y) (c.row a)
    - l2Pair (highCouplingField c K S x.1 x.2.1) (c.row a)) / (4 * Real.pi)

def lowCoef (B : CellBases) (x : FieldTuple k) (i : ℤ × Fin 3 × Fin 4 × ℕ × ℕ) : ℂ :=
  if h : i.2.2.1.val < 3 then
    B.coef K (fun p => K.lowStrainAt c.order i.1 S.degHigh x.2.1 p i.2.1 ⟨i.2.2.1.val, h⟩) i.2.2.2.1 i.2.2.2.2
  else B.coef K (fun p => K.lowVelocityAt c.order i.1 S.degHigh x.1 p i.2.1) i.2.2.2.1 i.2.2.2.2

def farVector (B : CellBases) (x : FieldTuple k) (ζ : Fin k → ℝ) :
    (ℤ × Fin 3 × Fin 4 × ℕ × ℕ) ⊕ (Fin k ⊕ Fin k) → ℂ :=
  Sum.elim (lowCoef c K S B x) (Sum.elim (fun i => ((x.2.2.2.1 i : ℝ) : ℂ)) (fun i => ((ζ i : ℝ) : ℂ)))

def farFormValue (B : CellBases) (x : FieldTuple k) (ζ : Fin k → ℝ) : ℝ :=
  (∑ i ∈ R.farSupport.disjSum Finset.univ, ∑ i' ∈ R.farSupport.disjSum Finset.univ,
    (starRingEnd ℂ) (farVector c K S B x ζ i) * R.farKernel i i' * farVector c K S B x ζ i').re

def rowResidual (α : ℝ) (B : CellBases) (x : FieldTuple k) (ζ : Fin k → ℝ) (a : Fin N) : ℝ :=
  lowRowValue c K S α x a - rowYPair c K S R B x.2.2.2.1 ζ x.1 x.2.1 a

def cellForm (α : ℝ) (B : CellBases) (Cl : CellClasses) (x : FieldTuple k) (ζ : Fin k → ℝ) : ℝ :=
  localCellForm c K S Cl x.2.2.2.1 ζ x.1 x.2.1 x.2.2.1
    - nearWeighted c K S B x.2.2.2.1 ζ x.1 x.2.1 R
    - farFormValue c K S R B x ζ / R.farShare
    + ∑ b : Fin R.reducerCount, (∑ a ∈ R.rowSet, R.reducer b a * rowResidual c K S R α B x ζ a) ^ 2

end CellScalars

end CellAnalysis


namespace CellAnalysis

open SteadyCert Assembly

structure IsCellData (α : ℝ) {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases)
    (Cl : CellClasses) {slots : ℕ} (R : CellRows N slots k) : Prop where
  box : IsCellBox K
  scalars : IsCellScalars α c K S
  bases : IsCellBases K B
  weight_axisymmetric : ∀ p ∈ K.rect, ∀ θ : ℝ, c.weight (cylPoint p.1 θ p.2) = CellScalars.sampleWeight c p
  model_mirror : ∀ y ∈ K.solid, cylHeight y ≠ 0 → c.modelVelocity (mirror y) = mirror (c.modelVelocity y) ∧
    c.modelCurl (mirror y) = -mirror (c.modelCurl y) ∧
    (∀ u, c.modelStrain (mirror y) u = mirror (c.modelStrain y (mirror u))) ∧
    (∀ u, c.modelCurlGrad (mirror y) u = -mirror (c.modelCurlGrad y (mirror u))) ∧
    ∀ i, (∀ u, c.modelActuatorGrad i (mirror y) u = mirror (c.modelActuatorGrad i y (mirror u))) ∧
      (∀ u, c.modelPinField i (mirror y) u = mirror (c.modelPinField i y (mirror u)))
  solid_in_region : K.solid ⊆ c.cellRegion
  model_strain_symm : ∀ y (u w : Space), inner ℝ (c.modelStrain y u) w = inner ℝ u (c.modelStrain y w)
  actuator_memLp : ∀ i, MemLp (c.modelActuator i) 2 volume
  mean_le : ∀ p ∈ Set.Ioo K.r₁ K.r₂ ×ˢ Set.Ioo K.z₁ K.z₂, p.1 ≠ 0 → OpBound (modeMat c.order 0 c.modelCurlGrad p.1 p.2) (S.meanGradBound p)
  wave_le : ∀ p ∈ Set.Ioo K.r₁ K.r₂ ×ˢ Set.Ioo K.z₁ K.z₂, p.1 ≠ 0 → ∀ θ : ℝ, OpBound (fun a b => (frameMat θ (c.modelCurlGrad (cylPoint p.1 θ p.2)) a b : ℂ)
    - modeMat c.order 0 c.modelCurlGrad p.1 p.2 a b) (S.waveGradBound p)
  curlGrad_traceFree : ∀ p ∈ K.rect, p.1 ≠ 0 → ∀ θ : ℝ, ∑ i : Fin 3, entry (c.modelCurlGrad (cylPoint p.1 θ p.2)) i i = 0
  class_regular : ∀ i, Measurable (Cl.strainDev i) ∧ Measurable (Cl.gradDev i) ∧ Measurable (Cl.velocityDev i) ∧
    Measurable (Cl.curlDev i) ∧ ∃ C : ℝ, ∀ p ∈ K.rect, |Cl.strainDev i p| ≤ C ∧ |Cl.gradDev i p| ≤ C ∧
      |Cl.velocityDev i p| ≤ C ∧ |Cl.curlDev i p| ≤ C
  yModes_contain : S.resolved ∪ S.band ⊆ R.yModes
  linear_modes : ∀ n ∉ R.yModes, ∀ p ∈ Set.Ioo K.r₁ K.r₂ ×ˢ Set.Ioo K.z₁ K.z₂, p.1 ≠ 0 → ∀ i,
    modeMat c.order n (c.modelActuatorGrad i) p.1 p.2 = 0 ∧ modeMat c.order n (c.modelPinField i) p.1 p.2 = 0
  rows_in_cell : ∀ a ∈ R.rowSet, ∀ y ∉ K.solid, c.row a y = 0
  row_modes : ∀ a ∈ R.rowSet, ∀ n ∉ R.rowModes, ∀ p ∈ K.rect, CellScalars.rowMode c a n p = 0
  row_mode_of : ∀ a ∈ R.rowSet, ∀ n, n ≠ R.rowModeOf a → n ≠ -R.rowModeOf a → ∀ p ∈ K.rect,
    CellScalars.rowMode c a n p = 0
  row_mode_resolved : ∀ a ∈ R.rowSet, R.rowModeOf a ∈ S.resolved
  rowWeight_pos : ∀ a ∈ R.rowSet, 0 < c.rowWeight a
  class_modes_symm : ∀ i n, n ∈ Cl.modes i ↔ -n ∈ Cl.modes i
  class_disjoint : ∀ i j, i ≠ j → Disjoint (Cl.modes i) (Cl.modes j)
  class_cover : ∀ n ∈ S.resolved, ∀ n' ∉ S.resolved ∪ S.band,
    (∃ p ∈ Set.Ioo K.r₁ K.r₂ ×ˢ Set.Ioo K.z₁ K.z₂, p.1 ≠ 0 ∧ (modeVec c.order (n - n') c.modelVelocity p.1 p.2 ≠ 0 ∨
      modeVec c.order (n - n') c.modelCurl p.1 p.2 ≠ 0 ∨
      modeMat c.order (n - n') c.modelStrain p.1 p.2 ≠ 0 ∨ modeMat c.order (n - n') c.modelCurlGrad p.1 p.2 ≠ 0)) →
    ∃ i, n - n' ∈ Cl.modes i
  class_resolved : ∀ i, Cl.resolvedPart i ⊆ S.resolved
  class_resolved_cover : ∀ i, ∀ n ∈ S.resolved, (∃ n' ∉ S.resolved ∪ S.band, n - n' ∈ Cl.modes i) →
    n ∈ Cl.resolvedPart i
  class_weights_pos : ∀ i, 0 < Cl.shareWeight i ∧ 0 < Cl.rowWeight i
  class_bounds : ∀ i, ∀ p ∈ Set.Ioo K.r₁ K.r₂ ×ˢ Set.Ioo K.z₁ K.z₂, p.1 ≠ 0 → ∀ θ : ℝ,
    OpBound (classField c.order (Cl.modes i) c.modelStrain p θ) (Cl.strainDev i p) ∧
    OpBound (classField c.order (Cl.modes i) c.modelCurlGrad p θ) (Cl.gradDev i p) ∧
    vecSq (classVec c.order (Cl.modes i) c.modelVelocity p θ) ≤ Cl.velocityDev i p ^ 2 ∧
    vecSq (classVec c.order (Cl.modes i) c.modelCurl p θ) ≤ Cl.curlDev i p ^ 2
  class_devs_nonneg : ∀ i p, 0 ≤ Cl.strainDev i p ∧ 0 ≤ Cl.gradDev i p ∧ 0 ≤ Cl.velocityDev i p ∧ 0 ≤ Cl.curlDev i p
  penalty_ge : ∀ p ∈ K.rect,
    (∑ i, (1 / 2) * Exterior.traceFreeConst * Cl.gradDev i p * S.splitLength / Cl.shareWeight i) ≤ S.penaltyStrain ∧
    (∑ i, (Cl.strainDev i p / Cl.shareWeight i + 2 * Cl.rowWeight i * Cl.velocityDev i p ^ 2)) ≤ S.penaltyCurl ∧
    (∑ i, ((1 / 2) * Exterior.traceFreeConst * Cl.gradDev i p / (S.splitLength * Cl.shareWeight i)
      + 2 * Cl.rowWeight i * Cl.curlDev i p ^ 2)) ≤ S.penaltyVelocity
  farShare_mem : 0 < R.farShare ∧ R.farShare < 1
  multiplier_symm : R.multiplierMatrix.IsSymm
  multiplier_rows : ∀ a b, (a ∉ R.rowSet ∨ b ∉ R.rowSet) → R.multiplierMatrix a b = 0
  multiplier_bound : ∀ μ : Fin N → ℝ, (∀ a ∉ R.rowSet, μ a = 0) →
    (∑ a ∈ R.rowSet, μ a ^ 2 / (4 * Real.pi * c.rowWeight a)) + (∑ a ∈ R.rowSet, R.classRowWeight a * μ a ^ 2)
        + CellScalars.rowSquare c K S R B μ (fun _ _ => True)
        + CellScalars.rowSquareFar c K S R B μ / (1 - R.farShare)
      ≤ ∑ a ∈ R.rowSet, ∑ b ∈ R.rowSet, μ a * R.multiplierMatrix a b * μ b
  classRowWeight_ge : ∀ a ∈ R.rowSet,
    (∑ i, if R.rowModeOf a ∈ Cl.resolvedPart i then 1 / (4 * Real.pi * Cl.rowWeight i) else 0) ≤ R.classRowWeight a
  far_bound : ∀ x : FieldTuple k, IsAdmissible c x → ∀ ζ : Fin k → ℝ,
    CellScalars.farWeighted c K S B x.2.2.2.1 ζ x.1 x.2.1 R ≤ CellScalars.farFormValue c K S R B x ζ
  reducer_bound : ∀ w : Fin R.reducerCount → ℝ,
    (∑ a ∈ R.rowSet, ∑ b ∈ R.rowSet, (∑ i, R.reducer i a * w i) * R.multiplierMatrix a b * (∑ i, R.reducer i b * w i))
      ≤ ∑ i, w i ^ 2

end CellAnalysis

end CellCert

end Breakdown
end
end

/- Breakdown.FracCell.ParamDefs -/
section

open Matrix

noncomputable section

namespace Breakdown.CellCert.CellFormula

namespace ParamData

variable {D : Type} [Fintype D] [DecidableEq D] (P : ParamData D)

end ParamData

def ParamRecoverStatement : Prop :=
  ∀ {D : Type} [Fintype D] [DecidableEq D] (P : ParamData D), IsParamData P →
    ∀ u : D → ℂ, P.relation *ᵥ u = 0 → P.param u = u

end Breakdown.CellCert.CellFormula
end
end

/- Breakdown.FracCell.FormulaDataDefs -/
section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellFormula

open SteadyCert Assembly CellAnalysis

def radialFaceMoment (K : CellBox) (F dF : ℝ × ℝ → ℂ) (e : Fin 2) (t : ℝ → ℝ) : ℂ :=
  if e = 1 then radialStripMoment K.r₂ K.r₁ K.z₁ K.z₂ F dF t
  else radialStripMoment K.r₁ K.r₂ K.z₁ K.z₂ F dF t

def heightFaceMoment (K : CellBox) (F dF : ℝ × ℝ → ℂ) (e : Fin 2) (t : ℝ → ℝ) : ℂ :=
  if e = 1 then heightStripMoment K.z₂ K.z₁ K.r₁ K.r₂ (fun r => r) F dF t
  else heightStripMoment K.z₁ K.z₂ K.r₁ K.r₂ (fun r => r) F dF t

namespace FaceSegment

variable (S : FaceSegment)

end FaceSegment

namespace CellDatum

variable {modes : Finset ℤ} {Q q segs psegs corners : ℕ}

end CellDatum

namespace CellLayout

variable (L : CellLayout)

end CellLayout


namespace CellLayout

variable (L : CellLayout)

end CellLayout

namespace CellLayout

variable (L : CellLayout)

end CellLayout

def LowEntryStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ i d, L.lowEntry i = some d → L.trueData x d = CellScalars.lowCoef c K S B x i

def AdmissiblePotentialStatement : Prop :=
  ∀ Q : Space → Space, IsGradientField Q → ∃ q, IsPotentialOf Q q

def SegmentIndependenceStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (x : FieldTuple k), IsAdmissible c x →
    ∀ (L : CellLayout), L.order = c.order → ∀ (n : ℤ) (S S' : FaceSegment),
      IsFaceSegment S → IsFaceSegment S' → S.radial = S'.radial → S.level = S'.level → S.lo = S'.lo →
        S.hi = S'.hi → S.testCoef = S'.testCoef → (S.radial → S.level ≠ 0) →
        (S.radial → 0 ≤ min S.level S.other ∧ 0 ≤ min S'.level S'.other) → ∀ (a : Fin 3) (d : ℕ),
          S.moment false (L.velMode n x a) (L.gradModeOf n x a 0) (L.gradModeOf n x a 2) d =
            S'.moment false (L.velMode n x a) (L.gradModeOf n x a 0) (L.gradModeOf n x a 2) d ∧
          (if S.radial then S.moment true (L.gradModeOf n x a 0) (L.secondModeOf n x a 0 0) (L.secondModeOf n x a 0 2) d
            else S.moment true (L.gradModeOf n x a 2) (L.secondModeOf n x a 2 0) (L.secondModeOf n x a 2 2) d) =
          (if S'.radial then S'.moment true (L.gradModeOf n x a 0) (L.secondModeOf n x a 0 0) (L.secondModeOf n x a 0 2) d
            else S'.moment true (L.gradModeOf n x a 2) (L.secondModeOf n x a 2 0) (L.secondModeOf n x a 2 2) d) ∧
          S.moment true (L.pressMode n x) (L.pressureGradMode n x 0) (L.pressureGradMode n x 2) d =
            S'.moment true (L.pressMode n x) (L.pressureGradMode n x 0) (L.pressureGradMode n x 2) d

def CornerIndependenceStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (x : FieldTuple k), IsAdmissible c x →
    ∀ (L : CellLayout), L.order = c.order → ∀ (n : ℤ) (cr cz orr oz orr' oz' : ℝ), cr ≠ 0 → orr ≠ cr → oz ≠ cz →
      orr' ≠ cr → oz' ≠ cz → 0 ≤ min cr orr → 0 ≤ min cr orr' → ∀ a : Fin 3,
        cornerMoment cr orr cz oz (L.velMode n x a) (L.gradModeOf n x a 0) (L.gradModeOf n x a 2)
            (L.secondModeOf n x a 0 2) =
          cornerMoment cr orr' cz oz' (L.velMode n x a) (L.gradModeOf n x a 0) (L.gradModeOf n x a 2)
            (L.secondModeOf n x a 0 2)

def RelationsHoldStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ ρ : L.RelIndex, ∑ d, L.relationRow ρ d * L.trueData x d = 0

def TrueParamStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ (P : ParamData L.Datum) (sel : Fin P.relCount → L.RelIndex), IsCellParam L P sel →
      ∀ x : FieldTuple k, IsAdmissible c x → P.param (L.trueData x) = L.trueData x

namespace CellLayout

variable (L : CellLayout)

def strainFaceValue {k : ℕ} (n : ℤ) (x : FieldTuple k) (e : Fin 4) (a b : Fin 3) (l : ℕ) : ℂ :=
  if e.val < 2 then radialFaceMoment L.box (L.gradModeOf n x a b) (L.secondModeOf n x a b 0)
      (sideRadialIndex e) (L.bases.heightPoly l)
  else heightFaceMoment L.box (L.gradModeOf n x a b) (L.secondModeOf n x a b 2)
      (sideHeightIndex e) (L.bases.radialPoly l)

end CellLayout

def StrainFaceStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ (n : L.modes) (e : Fin 4) (a b : Fin 3) (l : ℕ), l ≤ L.degSide → (e.val = 0 → K.r₁ ≠ 0) →
        L.strainFaceValue n x e a b l = ∑ d, L.strainFaceRow n e a b l d * L.trueData x d


namespace CellLayout

variable (L : CellLayout)

end CellLayout

def ConjugateDataStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsPressureLayout c K S B L → ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ d, L.trueData x (L.conjDatum d) = (starRingEnd ℂ) (L.trueData x d)

def PlaneDeletedStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsPressureLayout c K S B L → ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ d, L.IsPlaneDeleted d → L.trueData x d = 0

namespace CellLayout

variable (L : CellLayout)

end CellLayout

structure IsGaugeShift {k N : ℕ} (c : FracCellData k N) (L : CellLayout) (g : GaugeShift k) : Prop where
  linear : ∀ (x y : FieldTuple k) (a b : ℝ), IsAdmissible c x → IsAdmissible c y →
    g.left (a • x + b • y) = a * g.left x + b * g.left y ∧
      g.right (a • x + b • y) = a * g.right x + b * g.right y ∧
      ∀ r, g.point (a • x + b • y) r = a * g.point x r + b * g.point y r
  point_left : L.box.r₁ ≠ 0 → ∀ x, g.point x L.box.r₁ = g.left x
  point_right : ∀ x, g.point x L.box.r₂ = g.right x

namespace CellLayout

variable (L : CellLayout)

def rootShifted {k : ℕ} (left right : FieldTuple k → ℝ) (x : FieldTuple k)
    (i : Fin L.presCount × Fin L.degSide) : ℝ :=
  L.pressureDatumValue x i + L.shiftCoefLeft i * left x + L.shiftCoefRight i * right x

end CellLayout

def GaugeShiftOfStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout)
    (sp : GaugeSpec L), IsPressureLayout c K S B L → IsGaugeSpec L sp →
    ∀ left right : FieldTuple k → ℝ,
      (∀ (x y : FieldTuple k) (a b : ℝ), IsAdmissible c x → IsAdmissible c y →
        left (a • x + b • y) = a * left x + b * left y ∧ right (a • x + b • y) = a * right x + b * right y) →
      (∀ e, sp.edge = some e → ∀ x, IsAdmissible c x → right x = left x + L.gaugeJump sp x) →
      (∀ r ∈ sp.roots, ∀ x, IsAdmissible c x → L.rootShifted left right x r = 0) →
      IsGaugeShift c L (L.gaugeShiftOf left right) ∧
        ∀ x : FieldTuple k, IsAdmissible c x → ∀ d, L.IsGaugeDeleted d →
          L.shiftedData (L.gaugeShiftOf left right) x d = 0

def ShiftedRealReductionStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout)
    (g : GaugeShift k), IsPressureLayout c K S B L → IsGaugeShift c L g → ∀ x : FieldTuple k, IsAdmissible c x →
      (∀ d, L.IsGaugeDeleted d → L.shiftedData g x d = 0) →
      L.expandSystem (L.realPart (L.shiftedData g x)) = L.realPart (L.shiftedData g x)

def ShiftedParamStatement : Prop :=
  ∀ {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases) (L : CellLayout),
    IsCellLayout c K S B L → ∀ (P : ParamData L.Datum) (sel : Fin P.relCount → L.RelIndex), IsCellParam L P sel →
      ∀ (g : GaugeShift k) (x : FieldTuple k), IsAdmissible c x →
        P.param (L.shiftedData g x) = L.shiftedData g x

end CellFormula

end CellCert

end Breakdown
end
end

/- Breakdown.FracCell.EnergyDefs -/
section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellEnergy

open CellAnalysis CellFormula

section Rows

variable {D : Type} [Fintype D] [DecidableEq D]

def rowApply (row : D → ℂ) (u : D → ℂ) : ℂ := ∑ d, row d * u d

end Rows

section Cell

variable {D : Type} [Fintype D] [DecidableEq D] {modes : Finset ℤ} {Q q : ℕ}
  (K : CellBox) (B : CellBases) (I : LowIndex D modes Q q)

end Cell

section Low

variable {D : Type} [Fintype D] [DecidableEq D] {modes : Finset ℤ} {Q q : ℕ} (I : LowIndex D modes Q q)

end Low

section Forms

open SteadyCert Assembly

variable {D : Type} [Fintype D] [DecidableEq D] {k N : ℕ} (c : FracCellData k N) (K : CellBox) (B : CellBases)
  (S : CellScalars) (Cl : CellClasses) {modes : Finset ℤ} {Q q : ℕ} (I : LowIndex D modes Q q)

def dataVector (u : D → ℂ) (κ ζ : Fin k → ℝ) : D ⊕ (Fin k ⊕ Fin k) → ℂ :=
  Sum.elim u (Sum.elim (fun i => ((κ i : ℝ) : ℂ)) (fun i => ((ζ i : ℝ) : ℂ)))

end Forms

structure Represents {D : Type} [Fintype D] [DecidableEq D] {modes : Finset ℤ} {Q q : ℕ}
    (K : CellBox) (B : CellBases) (I : LowIndex D modes Q q) (m : ℕ) (v : Space → Space)
    (G : Space → (Space →L[ℝ] Space)) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (u : D → ℂ) : Prop where
  strain : ∀ n a b j l, u (I.strainSlot n a b j l) = B.coef K (gradMode m n G a b) j l
  velocity : ∀ n a j l, u (I.velocitySlot n a j l) = B.coef K (fun p => modeVec m n v p.1 p.2 a) j l
  radial_face : ∀ n e a b l, (e = 0 → K.r₁ ≠ 0) → rowApply (I.radialFaceRow n e a b l) u =
    radialFaceMoment K (gradMode m n G a b) (radialGradMode m n H a b) e (B.heightPoly l)
  height_face : ∀ n e a b j, rowApply (I.heightFaceRow n e a b j) u =
    heightFaceMoment K (gradMode m n G a b) (heightGradMode m n H a b) e (B.radialPoly j)

end CellEnergy

end CellCert

end Breakdown
end
end

/- Breakdown.FracCell.MeshSkeletonSegment -/
section

open MeasureTheory

noncomputable section

namespace Breakdown.CellCert.CellCoordinates

open SteadyCert Assembly CellAnalysis CellFormula

namespace MeshSkeletonInternal

def keySegment (rad : Bool) (lev lo hi : ℝ) (t : ℕ → ℕ → ℝ) : FaceSegment := ⟨rad, lev, lev + 1, lo, hi, t⟩

end MeshSkeletonInternal

end Breakdown.CellCert.CellCoordinates

end
end

/- Breakdown.Cert.Statement -/
section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

abbrev Symmetry := (Space ≃ₗᵢ[ℝ] Space) × ℝ

def matSq (G : Space →L[ℝ] Space) : ℝ := ∑ i : Fin 3, ‖G (unitVector i)‖ ^ 2

def matInner (G K : Space →L[ℝ] Space) : ℝ :=
  ∑ i : Fin 3, inner ℝ (G (unitVector i)) (K (unitVector i))

def secondDerivTrace (H : Space →L[ℝ] Space →L[ℝ] Space) : Space :=
  ∑ j : Fin 3, H (unitVector j) (unitVector j)

def periodLIntegral (f : ℝ → Space → ℝ) : ℝ≥0∞ :=
  ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (f σ y)

def periodBallLIntegral (r : ℝ) (f : ℝ → Space → ℝ) : ℝ≥0∞ :=
  ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y in Metric.closedBall (0 : Space) r, ENNReal.ofReal (f σ y)

def periodNorm (F : ℝ → Space → Space) : ℝ :=
  Real.sqrt (periodLIntegral (fun σ y => ‖F σ y‖ ^ 2)).toReal

def periodBallNorm (r : ℝ) (F : ℝ → Space → Space) : ℝ :=
  Real.sqrt (periodBallLIntegral r (fun σ y => ‖F σ y‖ ^ 2)).toReal

def vecNorm {k : ℕ} (x : Fin k → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)

def IsTimePeriodic {β : Type*} (f : ℝ → Space → β) : Prop := ∀ σ y, f (σ + 1) y = f σ y

def IsSpaceTimeTestVector (φ : ℝ → Space → Space) : Prop :=
  ContDiff ℝ ∞ (fun z : ℝ × Space => φ z.1 z.2) ∧
    HasCompactSupport (fun z : ℝ × Space => φ z.1 z.2)

structure IsPerturbation (Γ : Set Symmetry) (P : ℝ) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (g : ℝ → Space → Space) : Prop where
  measurable_velocity : AEStronglyMeasurable (fun z : ℝ × Space => v z.1 z.2) volume
  measurable_gradient : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume
  measurable_secondDeriv : AEStronglyMeasurable (fun z : ℝ × Space => H z.1 z.2) volume
  measurable_derivative : AEStronglyMeasurable (fun z : ℝ × Space => g z.1 z.2) volume
  periodic_velocity : IsTimePeriodic v
  periodic_gradient : IsTimePeriodic G
  periodic_secondDeriv : IsTimePeriodic H
  periodic_derivative : IsTimePeriodic g
  weak_gradient : ∀ᵐ σ, IsWeakGradient (v σ) (G σ)
  weak_secondDeriv : ∀ᵐ σ, ∀ j : Fin 3,
    IsWeakGradient (fun y => G σ y (unitVector j)) (fun y => (H σ y).flip (unitVector j))
  divergence_free : ∀ᵐ σ, ∀ᵐ y, ∑ i : Fin 3, (G σ y (unitVector i)) i = 0
  sixth_power : ∀ᵐ σ, ∫⁻ y, ENNReal.ofReal (‖v σ y‖ ^ 6) < ⊤
  gradient_finite : periodLIntegral (fun σ y => matSq (G σ y)) < ⊤
  sumSecondPartials_finite : periodLIntegral (fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2) < ⊤
  derivative_finite : periodLIntegral (fun σ y => ‖g σ y‖ ^ 2) < ⊤
  transport : ∀ φ, IsSpaceTimeTestVector φ →
    ∫ z : ℝ × Space, inner ℝ (v z.1 z.2) (-(1 / P) • deriv (fun s => φ s z.2) z.1 - φ z.1 z.2
      - (1 / 2 : ℝ) • fderiv ℝ (φ z.1) z.2 z.2) = ∫ z : ℝ × Space, inner ℝ (g z.1 z.2) (φ z.1 z.2)
  invariant : ∀ γ ∈ Γ, ∀ᵐ z : ℝ × Space, v (z.1 + γ.2) (γ.1 z.2) = γ.1 (v z.1 z.2)

def IsRightSide {k : ℕ} (W : ℝ → Space → Space) (b : Fin k → ℝ → Space → Space) (κ : Fin k → ℝ)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space)) (g F : ℝ → Space → Space) :
    Prop :=
  ∀ φ, IsSpaceTimeTestField φ →
    ∫ z : ℝ × Space, inner ℝ (F z.1 z.2) (φ z.1 z.2) =
      ∫ z : ℝ × Space, (inner ℝ (g z.1 z.2 + G z.1 z.2 (W z.1 z.2) + fderiv ℝ (W z.1) z.2 (v z.1 z.2)
        + ∑ i, κ i • b i z.1 z.2) (φ z.1 z.2) + matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2))

def weightedEnergy (w : Space → ℝ) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) : ℝ :=
  (periodLIntegral (fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2 + w y * matSq (G σ y))).toReal

def pinValue (χ G : ℝ → Space → (Space →L[ℝ] Space)) : ℝ :=
  ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, matInner (G σ y) (χ σ y)

structure IsProfileField (Γ : Set Symmetry) (w : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) : Prop where
  weak_gradient : IsWeakGradient w G
  weak_secondDeriv : ∀ j : Fin 3,
    IsWeakGradient (fun y => G y (unitVector j)) (fun y => (H y).flip (unitVector j))
  divergence_free : ∀ᵐ y, ∑ i : Fin 3, (G y (unitVector i)) i = 0
  sixth_power : ∫⁻ y, ENNReal.ofReal (‖w y‖ ^ 6) < ⊤
  gradient_finite : ∫⁻ y, ENNReal.ofReal (matSq (G y)) < ⊤
  sumSecondPartials_finite : ∫⁻ y, ENNReal.ofReal (‖secondDerivTrace (H y)‖ ^ 2) < ⊤
  invariant : ∀ γ ∈ Γ, γ.2 = 0 → ∀ᵐ y, w (γ.1 y) = γ.1 (w y)

def frozenForm (W : Space → Space) (w : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) : ℝ :=
  (∫ y, ‖secondDerivTrace (H y)‖ ^ 2) + (1 / 4 : ℝ) * (∫ y, matSq (G y))
    + ∫ y, inner ℝ (G y (W y) + fderiv ℝ W y (w y)) (-secondDerivTrace (H y))

def stationaryEnergy (w : Space → ℝ) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) : ℝ :=
  (∫ y, ‖secondDerivTrace (H y)‖ ^ 2) + ∫ y, w y * matSq (G y)

def defectField {k : ℕ} (P : ℝ) (W : ℝ → Space → Space) (q : ℝ → Space → ℝ)
    (b : Fin k → ℝ → Space → Space) (lam : Fin k → ℝ) (σ : ℝ) (y : Space) : Space :=
  (1 / P) • deriv (fun s => W s y) σ + (1 / 2 : ℝ) • W σ y + (1 / 2 : ℝ) • fderiv ℝ (W σ) y y
    - sumSecondPartialsAt (W σ) y + advectionAt (W σ) y + ∑ i, lam i • b i σ y + gradientAt (q σ) y

def supBoundFactor (w₀ : ℝ) : ℝ := 1 / Real.sqrt (2 * Real.pi * (2 * Real.sqrt w₀))

structure CertificateData (k : ℕ) where
  symmetries : Set Symmetry
  center : Fin k → ℝ
  radius : Fin k → ℝ
  period : (Fin k → ℝ) → ℝ
  profile : (Fin k → ℝ) → ℝ → Space → Space
  pressure : (Fin k → ℝ) → ℝ → Space → ℝ
  multiplier : (Fin k → ℝ) → Fin k → ℝ
  target : (Fin k → ℝ) → Fin k → ℝ
  actuator : Fin k → ℝ → Space → Space
  pin : Fin k → ℝ → Space → (Space →L[ℝ] Space)
  slope : Matrix (Fin k) (Fin k) ℝ
  slopeInverse : Matrix (Fin k) (Fin k) ℝ
  slopeOffset : Fin k → ℝ
  defectBound : (Fin k → ℝ) → ℝ
  defectBallBound : (Fin k → ℝ) → ℝ
  weight : ℝ
  weightFn : Space → ℝ
  weightMax : ℝ
  coerciveL2 : ℝ
  coerciveBall : ℝ
  coercivePin : ℝ
  coerciveTotal : ℝ
  ballRadius : ℝ
  decay : ℝ
  periodMax : ℝ
  twist : ℕ
  actuatorBound : ℝ
  formBound : ℝ
  defectMax : ℝ
  sizeBound : ℝ
  supBound : ℝ

def CertificateData.box {k : ℕ} (d : CertificateData k) : Set (Fin k → ℝ) :=
  Set.Icc (d.center - d.radius) (d.center + d.radius)

structure IsCertificate {k : ℕ} (d : CertificateData k) : Prop where
  radius_nonneg : ∀ i, 0 ≤ d.radius i
  weight_pos : 0 < d.weight
  weightFn_measurable : Measurable d.weightFn
  weightFn_lower : ∀ y, d.weight ≤ d.weightFn y
  weightFn_upper : ∀ y, d.weightFn y ≤ d.weightMax
  weightFn_invariant : ∀ γ ∈ d.symmetries, ∀ y, d.weightFn (γ.1 y) = d.weightFn y
  coerciveL2_nonneg : 0 ≤ d.coerciveL2
  coerciveBall_nonneg : 0 ≤ d.coerciveBall
  coercivePin_nonneg : 0 ≤ d.coercivePin
  coerciveTotal_ge : d.coerciveL2 + d.coerciveBall ≤ d.coerciveTotal
  coerciveTotal_pos : 0 < d.coerciveTotal
  actuatorBound_nonneg : 0 ≤ d.actuatorBound
  formBound_nonneg : 0 ≤ d.formBound
  sizeBound_nonneg : 0 ≤ d.sizeBound
  supBound_pos : 0 < d.supBound
  period_continuous : ContinuousOn d.period d.box
  period_pos : ∀ p ∈ d.box, 0 < d.period p
  period_le : ∀ p ∈ d.box, d.period p ≤ d.periodMax
  twist_pos : 0 < d.twist
  twist_mem : d.twist = 1 ∨ (d.twist = 2 ∧ ∃ Q, (Q, (1 / 2 : ℝ)) ∈ d.symmetries)
  multiplier_continuous : ContinuousOn d.multiplier d.box
  target_continuous : ContinuousOn d.target d.box
  profile_smooth : ContDiff ℝ 2 (fun q : (Fin k → ℝ) × ℝ × Space => d.profile q.1 q.2.1 q.2.2)
  profile_periodic : ∀ p, IsTimePeriodic (d.profile p)
  profile_divergence : ∀ p ∈ d.box, ∀ σ y, divergenceAt (d.profile p σ) y = 0
  profile_decay : ∀ p ∈ d.box, ∀ σ y, ∀ j ≤ 2,
    ‖iteratedFDeriv ℝ j (d.profile p σ) y‖ ≤ d.decay / (1 + ‖y‖) ^ (j + 1)
  profile_invariant : ∀ p ∈ d.box, ∀ γ ∈ d.symmetries, ∀ σ y,
    d.profile p (σ + γ.2) (γ.1 y) = γ.1 (d.profile p σ y)
  pressure_smooth : ∀ p ∈ d.box, ContDiff ℝ 1 (fun z : ℝ × Space => d.pressure p z.1 z.2)
  pressure_periodic : ∀ p ∈ d.box, IsTimePeriodic (d.pressure p)
  actuator_measurable : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => d.actuator i z.1 z.2) volume
  actuator_periodic : ∀ i, IsTimePeriodic (d.actuator i)
  actuator_invariant : ∀ i, ∀ γ ∈ d.symmetries, ∀ᵐ z : ℝ × Space,
    d.actuator i (z.1 + γ.2) (γ.1 z.2) = γ.1 (d.actuator i z.1 z.2)
  actuator_norm : ∑ i, periodLIntegral (fun σ y => ‖d.actuator i σ y‖ ^ 2) ≤
    ENNReal.ofReal (d.actuatorBound ^ 2)
  pin_measurable : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => d.pin i z.1 z.2) volume
  pin_finite : ∀ i, periodLIntegral (fun σ y => matSq (d.pin i σ y)) < ⊤
  coercive : ∀ p ∈ d.box, ∀ v G H g, IsPerturbation d.symmetries (d.period p) v G H g →
    ∀ (κ : Fin k → ℝ) (F : ℝ → Space → Space),
      AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume → IsTimePeriodic F →
      periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ →
      IsRightSide (d.profile p) d.actuator κ v G g F →
      Real.sqrt (weightedEnergy d.weightFn G H + ∑ i, κ i ^ 2) ≤
        d.coerciveL2 * periodNorm F + d.coerciveBall * periodBallNorm d.ballRadius F
          + d.coercivePin * vecNorm (fun i => pinValue (d.pin i) G)
  frozen_form : ∀ p ∈ d.box, ∀ σ w G H, IsProfileField d.symmetries w G H →
    -d.formBound * stationaryEnergy d.weightFn G H ≤ frozenForm (d.profile p σ) w G H
  defect_nonneg : ∀ p ∈ d.box, 0 ≤ d.defectBound p ∧ 0 ≤ d.defectBallBound p
  defect_l2 : ∀ p ∈ d.box,
    periodLIntegral (fun σ y => ‖defectField (d.period p) (d.profile p) (d.pressure p) d.actuator
      (d.multiplier p) σ y‖ ^ 2) ≤ ENNReal.ofReal (d.defectBound p ^ 2)
  defect_ball : ∀ p ∈ d.box,
    periodBallLIntegral d.ballRadius (fun σ y => ‖defectField (d.period p) (d.profile p)
      (d.pressure p) d.actuator (d.multiplier p) σ y‖ ^ 2) ≤ ENNReal.ofReal (d.defectBallBound p ^ 2)
  defect_le : ∀ p ∈ d.box, d.defectBound p ≤ d.defectMax
  size : ∀ p ∈ d.box, d.coerciveL2 * d.defectBound p + d.coerciveBall * d.defectBallBound p
    + d.coercivePin * vecNorm (fun i => d.target p i
      - pinValue (d.pin i) (fun σ y => fderiv ℝ (d.profile p σ) y)) ≤ d.sizeBound
  small_first : 2 * d.coerciveTotal * supBoundFactor d.weight * d.supBound < 1
  small_second : 4 * d.sizeBound ^ 2 * ((1 / d.weight + 2 * (d.periodMax / d.twist) * d.formBound)
      + 2 * (d.periodMax / d.twist) * d.actuatorBound + 2 * (d.periodMax / d.twist) / d.coerciveTotal) ≤
    d.supBound ^ 2
  small_third : 4 * (1 / d.weight + 2 * (d.periodMax / d.twist) * d.formBound) * d.sizeBound ^ 2
    + 4 * (d.periodMax / d.twist) * d.sizeBound * (d.defectMax + 2 * supBoundFactor d.weight * d.sizeBound * d.supBound
      + 2 * d.actuatorBound * d.sizeBound) ≤ d.supBound ^ 2
  slope_inverse : d.slopeInverse * d.slope = 1
  slope_offset : ∀ p ∈ d.box, ∀ j,
    |d.multiplier p j - (d.slope.mulVec (p - d.center)) j| ≤ d.slopeOffset j
  inclusion : ∀ i, ∑ j, |d.slopeInverse i j| * (2 * d.sizeBound + d.slopeOffset j) ≤ d.radius i
  nontrivial : ∀ p ∈ d.box, 4 * d.sizeBound ^ 2 / d.weight <
    (periodLIntegral (fun σ y => matSq (fderiv ℝ (d.profile p σ) y))).toReal

def CertificateHypothesis : Prop := ∃ (k : ℕ) (d : CertificateData k), IsCertificate d

end Breakdown
end
end

/- Breakdown.Cert.CoerciveStatement -/
section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

def CoerciveClause {k : ℕ} (d : CertificateData k) : Prop :=
  ∀ p ∈ d.box, ∀ v G H g, IsPerturbation d.symmetries (d.period p) v G H g →
    ∀ (κ : Fin k → ℝ) (F : ℝ → Space → Space),
      AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume → IsTimePeriodic F →
      periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ →
      IsRightSide (d.profile p) d.actuator κ v G g F →
      Real.sqrt (weightedEnergy d.weightFn G H + ∑ i, κ i ^ 2) ≤
        d.coerciveL2 * periodNorm F + d.coerciveBall * periodBallNorm d.ballRadius F
          + d.coercivePin * vecNorm (fun i => pinValue (d.pin i) G)

theorem coerciveClause_of_isCertificate {k : ℕ} {d : CertificateData k} (h : IsCertificate d) :
    CoerciveClause d :=
  h.coercive

def periodPairing (F M : ℝ → Space → Space) : ℝ :=
  ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (F σ y) (M σ y)

structure MultiplierInequality {k : ℕ} (d : CertificateData k) (c cμ t a K : ℝ) : Prop where
  c_pos : 0 < c
  cμ_nonneg : 0 ≤ cμ
  t_nonneg : 0 ≤ t
  a_nonneg : 0 ≤ a
  K_nonneg : 0 ≤ K
  bound : ∀ p ∈ d.box, ∀ v G H g, IsPerturbation d.symmetries (d.period p) v G H g →
    ∀ (κ : Fin k → ℝ) (F : ℝ → Space → Space),
      AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume → IsTimePeriodic F →
      periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ →
      IsRightSide (d.profile p) d.actuator κ v G g F →
      ∃ (M : ℝ → Space → Space) (n : ℝ),
        AEStronglyMeasurable (fun z : ℝ × Space => M z.1 z.2) volume ∧
        periodLIntegral (fun σ y => ‖M σ y‖ ^ 2) < ⊤ ∧ 0 ≤ n ∧
        periodNorm M ≤ a * Real.sqrt (c * weightedEnergy d.weightFn G H + cμ * n ^ 2) ∧
        c * (weightedEnergy d.weightFn G H + ∑ i, κ i ^ 2) + cμ * n ^ 2 ≤
          periodPairing F M + c * K ^ 2 * periodBallNorm d.ballRadius F ^ 2
            + t * vecNorm (fun i => pinValue (d.pin i) G) ^ 2

theorem periodPairing_abs_le {F M : ℝ → Space → Space}
    (hF : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume)
    (hM : AEStronglyMeasurable (fun z : ℝ × Space => M z.1 z.2) volume)
    (hF2 : periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤)
    (hM2 : periodLIntegral (fun σ y => ‖M σ y‖ ^ 2) < ⊤) :
    |periodPairing F M| ≤ periodNorm F * periodNorm M := by
  set μ : Measure (ℝ × Space) := (volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume with hμ
  have hμ' : μ = (volume : Measure (ℝ × Space)).restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
    rw [hμ, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  set f : ℝ × Space → Space := fun z => F z.1 z.2 with hf
  set m : ℝ × Space → Space := fun z => M z.1 z.2 with hm
  have hFμ : AEStronglyMeasurable f μ := by rw [hμ']; exact hF.restrict
  have hMμ : AEStronglyMeasurable m μ := by rw [hμ']; exact hM.restrict
  have hlin : ∀ (u : ℝ × Space → Space), AEStronglyMeasurable u μ →
      ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (‖u (σ, y)‖ ^ 2)
        = ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2) ∂μ := by
    intro u hu
    rw [hμ]
    exact (lintegral_prod (fun z => ENNReal.ofReal (‖u z‖ ^ 2))
      ((hu.norm.aemeasurable.pow_const 2).ennreal_ofReal)).symm
  have hsq : ∀ (u : ℝ × Space → Space), AEStronglyMeasurable u μ →
      ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2) ∂μ < ⊤ → Integrable (fun z => ‖u z‖ ^ 2) μ := by
    intro u hu hfin
    refine (integrable_toReal_of_lintegral_ne_top (hu.norm.pow 2).aemeasurable.ennreal_ofReal
      hfin.ne).congr ?_
    exact ae_of_all _ (fun z => ENNReal.toReal_ofReal (sq_nonneg _))
  have hFl : ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ < ⊤ := by rw [← hlin f hFμ]; exact hF2
  have hMl : ∫⁻ z, ENNReal.ofReal (‖m z‖ ^ 2) ∂μ < ⊤ := by rw [← hlin m hMμ]; exact hM2
  have hFi := hsq f hFμ hFl
  have hMi := hsq m hMμ hMl
  have hbd : ∀ z, ‖f z‖ * ‖m z‖ ≤ (‖f z‖ ^ 2 + ‖m z‖ ^ 2) / 2 := fun z => by
    nlinarith [sq_nonneg (‖f z‖ - ‖m z‖)]
  have hprod : Integrable (fun z => ‖f z‖ * ‖m z‖) μ := by
    refine Integrable.mono' ((hFi.add hMi).div_const 2) (hFμ.norm.mul hMμ.norm) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact hbd z
  have hinner : Integrable (fun z => inner ℝ (f z) (m z)) μ := by
    refine Integrable.mono' hprod (hFμ.inner hMμ) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm _ _
  have hpair : periodPairing F M = ∫ z, inner ℝ (f z) (m z) ∂μ := by
    rw [hμ, integral_prod _ hinner]
    rfl
  have hFL : MemLp (fun z => ‖f z‖) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    exact ((memLp_two_iff_integrable_sq_norm hFμ).2 hFi).norm
  have hML : MemLp (fun z => ‖m z‖) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    exact ((memLp_two_iff_integrable_sq_norm hMμ).2 hMi).norm
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun z => norm_nonneg (f z)) (ae_of_all _ fun z => norm_nonneg (m z)) hFL hML
  have hnF : ∫ z, ‖f z‖ ^ (2 : ℝ) ∂μ = (periodLIntegral (fun σ y => ‖F σ y‖ ^ 2)).toReal := by
    have e : (fun z => ‖f z‖ ^ (2 : ℝ)) = fun z => ‖f z‖ ^ 2 := by
      funext z; exact Real.rpow_two _
    rw [e, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => sq_nonneg _)
      (hFμ.norm.pow 2), ← hlin f hFμ]
    rfl
  have hnM : ∫ z, ‖m z‖ ^ (2 : ℝ) ∂μ = (periodLIntegral (fun σ y => ‖M σ y‖ ^ 2)).toReal := by
    have e : (fun z => ‖m z‖ ^ (2 : ℝ)) = fun z => ‖m z‖ ^ 2 := by
      funext z; exact Real.rpow_two _
    rw [e, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => sq_nonneg _)
      (hMμ.norm.pow 2), ← hlin m hMμ]
    rfl
  rw [hnF, hnM, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hH
  rw [hpair, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono hinner.norm hprod (fun z => ?_)).trans hH
  exact abs_real_inner_le_norm _ _

theorem le_add_of_sq_le {x a b : ℝ} (_hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : x ^ 2 ≤ a * x + b ^ 2) : x ≤ a + b := by
  by_contra hne
  have hlt : a + b < x := lt_of_not_ge hne
  nlinarith [mul_nonneg ha _hx, mul_nonneg hb _hx, mul_nonneg hb hb]

theorem coercive_scalar_core {c cμ t a K E S NF NB hh NM n Pr : ℝ} (hc : 0 < c) (hcμ : 0 ≤ cμ)
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hK : 0 ≤ K) (hE : 0 ≤ E) (hS : 0 ≤ S) (hNF : 0 ≤ NF) (hNB : 0 ≤ NB)
    (hh0 : 0 ≤ hh) (hMnorm : NM ≤ a * Real.sqrt (c * E + cμ * n ^ 2)) (hpair : Pr ≤ NF * NM)
    (hineq : c * (E + S) + cμ * n ^ 2 ≤ Pr + c * K ^ 2 * NB ^ 2 + t * hh ^ 2) :
    Real.sqrt (E + S) ≤ a / Real.sqrt c * NF + K * NB + Real.sqrt (t / c) * hh := by
  have hYin : 0 ≤ c * (E + S) + cμ * n ^ 2 := by positivity
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Real.sqrt (c * (E + S) + cμ * n ^ 2) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := hY ▸ Real.sqrt_nonneg _
  have hYsq : Y ^ 2 = c * (E + S) + cμ * n ^ 2 := hY ▸ Real.sq_sqrt hYin
  have hMY : NM ≤ a * Y := by
    refine hMnorm.trans (mul_le_mul_of_nonneg_left ?_ ha)
    rw [hY]
    exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hc.le hS])
  have hB20 : 0 ≤ c * K ^ 2 * NB ^ 2 + t * hh ^ 2 := by positivity
  obtain ⟨b, hb⟩ : ∃ b, b = Real.sqrt (c * K ^ 2 * NB ^ 2 + t * hh ^ 2) := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := hb ▸ Real.sqrt_nonneg _
  have hbsq : b ^ 2 = c * K ^ 2 * NB ^ 2 + t * hh ^ 2 := hb ▸ Real.sq_sqrt hB20
  have h1 : NF * NM ≤ NF * (a * Y) := mul_le_mul_of_nonneg_left hMY hNF
  have hYle : Y ≤ a * NF + b := by
    refine le_add_of_sq_le hY0 (mul_nonneg ha hNF) hb0 ?_
    rw [hYsq, hbsq]
    linarith
  have hsc := Real.sqrt_pos.2 hc
  have hsc2 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have hst2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
  have hbB : b ≤ Real.sqrt c * K * NB + Real.sqrt t * hh := by
    rw [hb]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hx : 0 ≤ Real.sqrt c * K * NB * (Real.sqrt t * hh) := by positivity
    have e1 : (Real.sqrt c * K * NB) ^ 2 = c * K ^ 2 * NB ^ 2 := by
      rw [mul_pow, mul_pow, hsc2]
    have e2 : (Real.sqrt t * hh) ^ 2 = t * hh ^ 2 := by
      rw [mul_pow, hst2]
    have e3 : (Real.sqrt c * K * NB + Real.sqrt t * hh) ^ 2
        = (Real.sqrt c * K * NB) ^ 2 + (Real.sqrt t * hh) ^ 2
          + 2 * (Real.sqrt c * K * NB * (Real.sqrt t * hh)) := by ring
    rw [e3, e1, e2]
    linarith
  have hZY : Real.sqrt c * Real.sqrt (E + S) ≤ Y := by
    rw [← Real.sqrt_mul hc.le, hY]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg hcμ (sq_nonneg n)))
  have e1 : Real.sqrt c * (a / Real.sqrt c * NF) = a * NF := by field_simp
  have e2 : Real.sqrt c * (Real.sqrt (t / c) * hh) = Real.sqrt t * hh := by
    rw [Real.sqrt_div' t hc.le]
    field_simp
  have hmain : Real.sqrt c * Real.sqrt (E + S) ≤
      Real.sqrt c * (a / Real.sqrt c * NF + K * NB + Real.sqrt (t / c) * hh) := by
    rw [mul_add, mul_add, e1, e2]
    nlinarith [hZY, hYle, hbB]
  exact le_of_mul_le_mul_left hmain hsc

theorem coerciveClause_of_multiplierInequality {k : ℕ} {d : CertificateData k} {c cμ t a K : ℝ}
    (h : MultiplierInequality d c cμ t a K) (hL2 : a / Real.sqrt c ≤ d.coerciveL2)
    (hBall : K ≤ d.coerciveBall) (hPin : Real.sqrt (t / c) ≤ d.coercivePin) :
    CoerciveClause d := by
  intro p hp v G H g hv κ F hFm hFp hF2 hR
  obtain ⟨M, n, hMm, hM2, hn, hMnorm, hineq⟩ := h.bound p hp v G H g hv κ F hFm hFp hF2 hR
  have hpair : periodPairing F M ≤ periodNorm F * periodNorm M :=
    (le_abs_self _).trans (periodPairing_abs_le hFm hMm hF2 hM2)
  have hbase := coercive_scalar_core h.c_pos h.cμ_nonneg h.t_nonneg h.a_nonneg h.K_nonneg
    (ENNReal.toReal_nonneg : 0 ≤ weightedEnergy d.weightFn G H)
    (Finset.sum_nonneg (fun i _ => sq_nonneg (κ i))) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) hMnorm hpair hineq
  refine hbase.trans ?_
  have hNF : 0 ≤ periodNorm F := Real.sqrt_nonneg _
  have hNB : 0 ≤ periodBallNorm d.ballRadius F := Real.sqrt_nonneg _
  have hh0 : 0 ≤ vecNorm (fun i => pinValue (d.pin i) G) := Real.sqrt_nonneg _
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hL2 hNF) (mul_le_mul_of_nonneg_right hBall hNB))
    (mul_le_mul_of_nonneg_right hPin hh0)

def axialRot (φ : ℝ) (y : Space) : Space :=
  (Real.cos φ * y 0 - Real.sin φ * y 1) • unitVector 0
    + (Real.sin φ * y 0 + Real.cos φ * y 1) • unitVector 1 + y 2 • unitVector 2

def alternatingSymbol (i j l : Fin 3) : ℝ :=
  (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * (((j : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * (((l : ℕ) : ℝ) - ((i : ℕ) : ℝ)) / 2

def modeAverage {β : Type*} (ι : ℤ × ℤ) (f : ℝ → ℝ → β → ℝ) (b : β) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ τ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * φ : ℝ) : ℂ) * Complex.I)) * ((f τ φ b : ℝ) : ℂ)

def modeVel (ι : ℤ × ℤ) (v : ℝ → Space → Space) (σ : ℝ) (y : Space) : Fin 3 → ℂ :=
  modeAverage ι (fun τ φ i => axialRot (-φ) (v (σ + τ) (axialRot φ y)) i)

def modeGrad (ι : ℤ × ℤ) (G : ℝ → Space → (Space →L[ℝ] Space)) (σ : ℝ) (y : Space) :
    Fin 3 × Fin 3 → ℂ :=
  modeAverage ι (fun τ φ ij =>
    axialRot (-φ) (G (σ + τ) (axialRot φ y) (axialRot φ (unitVector ij.2))) ij.1)

def modeSecondDeriv (ι : ℤ × ℤ) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (σ : ℝ) (y : Space) :
    Fin 3 × Fin 3 × Fin 3 → ℂ :=
  modeAverage ι (fun τ φ ijl =>
    axialRot (-φ) (H (σ + τ) (axialRot φ y) (axialRot φ (unitVector ijl.2.1))
      (axialRot φ (unitVector ijl.2.2))) ijl.1)

def cnormSq {β : Type*} [Fintype β] (x : β → ℂ) : ℝ := ∑ b, ‖x b‖ ^ 2

def curlOfGrad (g : Fin 3 × Fin 3 → ℂ) (i : Fin 3) : ℂ :=
  ∑ j : Fin 3, ∑ l : Fin 3, (alternatingSymbol i j l : ℂ) * g (l, j)

def curlGradOfSecondDeriv (h : Fin 3 × Fin 3 × Fin 3 → ℂ) (il : Fin 3 × Fin 3) : ℂ :=
  ∑ j : Fin 3, ∑ m : Fin 3, (alternatingSymbol il.1 j m : ℂ) * h (m, il.2, j)

def cylRadius (y : Space) : ℝ := Real.sqrt (y 0 ^ 2 + y 1 ^ 2)

def IsAxisymmetric (f : Space → ℝ) : Prop := ∀ φ y, f (axialRot φ y) = f y

def shiftedFrequency (P : ℝ) (rate : Space → ℝ) (ι : ℤ × ℤ) (y : Space) : ℝ :=
  2 * Real.pi * ι.1 / P + ι.2 * rate y

def meanField (W : ℝ → Space → Space) (y : Space) : Space :=
  ∑ i : Fin 3, (modeVel (0, 0) W 0 y i).re • unitVector i

def relativeVelocity (W : ℝ → Space → Space) (rate : Space → ℝ) (y : Space) : Space :=
  meanField W y + (1 / 2 : ℝ) • y - rate y • (-(y 1) • unitVector 0 + y 0 • unitVector 1)

def curlVec (G : Space →L[ℝ] Space) : Space :=
  ∑ i : Fin 3, (∑ j : Fin 3, ∑ l : Fin 3, alternatingSymbol i j l * G (unitVector j) l) • unitVector i

def vortGrad (DDW : Space →L[ℝ] Space →L[ℝ] Space) (j m : Fin 3) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, alternatingSymbol j a b * DDW (unitVector m) (unitVector a) b

def stretchForm (W : ℝ → Space → Space) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (σ : ℝ) (y : Space) : ℝ :=
  -(∑ i : Fin 3, ∑ j : Fin 3, curlVec (G σ y) i
      * ((fderiv ℝ (W σ) y (unitVector j) i + fderiv ℝ (W σ) y (unitVector i) j) / 2) * curlVec (G σ y) j)
    + ∑ j : Fin 3, (∑ m : Fin 3, v σ y m * vortGrad (fderiv ℝ (fun x => fderiv ℝ (W σ) x) y) j m)
        * curlVec (G σ y) j
    + (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ m : Fin 3, ∑ l : Fin 3, ∑ j : Fin 3,
        alternatingSymbol i m l * vortGrad (fderiv ℝ (fun x => fderiv ℝ (W σ) x) y) j m
          * G σ y (unitVector j) i * v σ y l

structure FlowBounds (C : Type) where
  perpSpeed : C → Space → ℝ
  meanVort : Space → ℝ
  meanVortGrad : Space → ℝ
  meanStretch : Space → ℝ
  meanGrad : Space → ℝ
  wave0 : Space → ℝ
  wave1 : Space → ℝ
  waveVort : Space → ℝ
  wave2 : Space → ℝ
  waveStretch : Space → ℝ
  waveVortGrad : Space → ℝ

structure ModeWeights (C : Type) where
  classOf : ℤ × ℤ → C
  waves : Finset (ℤ × ℤ)
  rate : C → Space → ℝ
  epsW : C → Space → ℝ
  muW : C → Space → ℝ
  convD : C → Space → ℝ
  convZ : C → Space → ℝ
  share1 : C → Space → ℝ
  share2 : Space → ℝ
  share4 : Space → ℝ
  len : Space → ℝ
  len2 : Space → ℝ
  eta : C → ℝ
  etaMin : ℝ
  c : ℝ
  cμ : ℝ

namespace ModeWeights

variable {C : Type} (m : ModeWeights C) (P : ℝ) (b : FlowBounds C) (w : Space → ℝ)

def eps (ι : ℤ × ℤ) (y : Space) : ℝ := |m.epsW (m.classOf ι) y|

def mu (ι : ℤ × ℤ) (y : Space) : ℝ := |m.muW (m.classOf ι) y|

def dop (ι : ℤ × ℤ) (y : Space) : ℝ := shiftedFrequency P (m.rate (m.classOf ι)) ι y

def epsGrad (ι : ℤ × ℤ) (y : Space) : ℝ := ‖fderiv ℝ (m.epsW (m.classOf ι)) y‖

def muGrad (ι : ℤ × ℤ) (y : Space) : ℝ := ‖fderiv ℝ (m.muW (m.classOf ι)) y‖

def epsNb (ι : ℤ × ℤ) (y : Space) : ℝ :=
  ((m.waves.sup fun α => ‖m.epsW (m.classOf (ι + α)) y‖₊ : NNReal) : ℝ)

def muNb (ι : ℤ × ℤ) (y : Space) : ℝ :=
  ((m.waves.sup fun α => ‖m.muW (m.classOf (ι + α)) y‖₊ : NNReal) : ℝ)

open Classical in
def ind (p : Prop) : ℝ := if p then 1 else 0

def shareHat (ι : ℤ × ℤ) (y : Space) : ℝ :=
  m.share1 (m.classOf ι) y * ind (0 < m.eps ι y + m.epsGrad ι y) + m.share2 y * ind (0 < m.epsNb ι y)

def secondDerivNorm (f : Space → ℝ) (y : Space) : ℝ := ‖iteratedFDeriv ℝ 2 f y‖

def coefA (ι : ℤ × ℤ) (y : Space) : ℝ :=
  1 / 4 + m.eps ι y * |m.dop P ι y|
    - (m.eps ι y * b.perpSpeed (m.classOf ι) y + m.epsGrad ι y) ^ 2 / (4 * m.share1 (m.classOf ι) y)
    - m.eps ι y ^ 2 * b.wave0 y ^ 2 / (4 * m.share2 y)
    - m.eps ι y * ((1 / 2) * b.meanVort y + |m.rate (m.classOf ι) y| + (1 / 2) * b.wave1 y
      + (1 / 2) * b.waveVort y + (1 / 2) * m.len2 y * b.wave2 y)

def coefAA (ι : ℤ × ℤ) (y : Space) : ℝ :=
  m.convZ (m.classOf ι) y - Real.sqrt 2 * m.eps ι y * b.meanVort y - secondDerivNorm (m.convD (m.classOf ι)) y
    - m.c * w y - m.epsNb ι y * (b.wave1 y + (1 / 2) * b.waveVort y) - m.share4 y * ind (0 < m.muNb ι y)

def penalty (ι : ℤ × ℤ) (y : Space) : ℝ :=
  (b.meanGrad y ^ 2 / m.eta (m.classOf ι) + (1 / 2) * m.eta (m.classOf ι) * m.mu ι y ^ 2)
      * ind (∃ x, m.muW (m.classOf ι) x ≠ 0)
    + (b.wave1 y ^ 2 / m.etaMin) * ind (∃ α ∈ m.waves, ∃ x, m.muW (m.classOf (ι + α)) x ≠ 0)

def coefB (ι : ℤ × ℤ) (y : Space) : ℝ :=
  (1 - m.cμ) * m.mu ι y * |m.dop P ι y| - m.mu ι y * |m.rate (m.classOf ι) y|
    - m.mu ι y ^ 2 * b.wave0 y ^ 2 / (4 * m.share4 y) - secondDerivNorm (m.convZ (m.classOf ι)) y
    - (1 / 2) * m.epsNb ι y * b.wave2 y / m.len2 y - m.penalty b ι y

def coefC (ι : ℤ × ℤ) (y : Space) : ℝ :=
  Real.sqrt 2 * m.eps ι y * b.meanVortGrad y + m.mu ι y * b.perpSpeed (m.classOf ι) y + m.muGrad ι y

def modeDensity (ι : ℤ × ℤ) (y : Space) (x2 xc x1 xo x0 : ℝ) : ℝ :=
  (m.convD (m.classOf ι) y - m.c) * x2 ^ 2 + (1 - m.shareHat ι y - m.convD (m.classOf ι) y) * xc ^ 2
    + (m.coefA P b ι y - m.convZ (m.classOf ι) y) * xo ^ 2 + m.coefAA b w ι y * x1 ^ 2
    + m.coefB P b ι y * x0 ^ 2 - m.coefC b ι y * x1 * x0

def modeTerm (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  m.modeDensity P b w ι y (Real.sqrt (cnormSq (modeSecondDeriv ι H σ y)))
    (Real.sqrt (cnormSq (curlGradOfSecondDeriv (modeSecondDeriv ι H σ y))))
    (Real.sqrt (cnormSq (modeGrad ι G σ y))) (Real.sqrt (cnormSq (curlOfGrad (modeGrad ι G σ y))))
    (Real.sqrt (cnormSq (modeVel ι v σ y)))

def frequencySeminormSq (v : ℝ → Space → Space) : ℝ≥0∞ :=
  ∑' ι : ℤ × ℤ, ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
    ENNReal.ofReal (m.mu ι y * |m.dop P ι y| * cnormSq (modeVel ι v σ y))

end ModeWeights

namespace ModeWeights

variable {C : Type} (m : ModeWeights C) (P : ℝ) (b : FlowBounds C) (w : Space → ℝ)

structure IsAdmissible (w₀ epsSup epsGradSup ratio : ℝ) : Prop where
  finite_classes : Finite C
  c_pos : 0 < m.c
  c_lt_one : m.c < 1
  cμ_pos : 0 < m.cμ
  cμ_lt_one : m.cμ < 1
  period_pos : 0 < P
  weight_pos : 0 < w₀
  weight_lower : ∀ y, w₀ ≤ w y
  weight_measurable : Measurable w
  weight_axi : IsAxisymmetric w
  waves_neg : ∀ α ∈ m.waves, -α ∈ m.waves
  waves_ne_zero : (0, 0) ∉ m.waves
  epsW_odd : ∀ ι y, m.epsW (m.classOf (-ι)) y = -m.epsW (m.classOf ι) y
  muW_odd : ∀ ι y, m.muW (m.classOf (-ι)) y = -m.muW (m.classOf ι) y
  rate_even : ∀ ι y, m.rate (m.classOf (-ι)) y = m.rate (m.classOf ι) y
  convD_even : ∀ ι y, m.convD (m.classOf (-ι)) y = m.convD (m.classOf ι) y
  convZ_even : ∀ ι y, m.convZ (m.classOf (-ι)) y = m.convZ (m.classOf ι) y
  share1_even : ∀ ι y, m.share1 (m.classOf (-ι)) y = m.share1 (m.classOf ι) y
  eta_even : ∀ ι, m.eta (m.classOf (-ι)) = m.eta (m.classOf ι)
  epsW_increment : ∀ c, ∃ K, LipschitzWith K (m.epsW c)
  muW_increment : ∀ c, ∃ K, LipschitzWith K (m.muW c)
  epsW_axi : ∀ c, IsAxisymmetric (m.epsW c)
  muW_axi : ∀ c, IsAxisymmetric (m.muW c)
  rate_axi : ∀ c, IsAxisymmetric (m.rate c)
  convD_axi : ∀ c, IsAxisymmetric (m.convD c)
  convZ_axi : ∀ c, IsAxisymmetric (m.convZ c)
  share1_axi : ∀ c, IsAxisymmetric (m.share1 c)
  share2_axi : IsAxisymmetric m.share2
  share4_axi : IsAxisymmetric m.share4
  len_axi : IsAxisymmetric m.len
  len2_axi : IsAxisymmetric m.len2
  rate_measurable : ∀ c, Measurable (m.rate c)
  share1_measurable : ∀ c, Measurable (m.share1 c)
  share2_measurable : Measurable m.share2
  share4_measurable : Measurable m.share4
  len_measurable : Measurable m.len
  len2_measurable : Measurable m.len2
  rate_bounded : ∃ B, ∀ c y, |m.rate c y| ≤ B
  epsW_sign : ∀ ι y, 0 ≤ m.dop P ι y * m.epsW (m.classOf ι) y
  muW_sign : ∀ ι y, 0 ≤ m.dop P ι y * m.muW (m.classOf ι) y
  epsW_le : ∀ c y, |m.epsW c y| ≤ epsSup
  epsW_grad_le : ∀ c y, ‖fderiv ℝ (m.epsW c) y‖ ≤ epsGradSup
  epsW_decay : ∃ B, ∀ c y, ‖y‖ * |m.epsW c y| ≤ B
  muW_decay : ∃ B, ∀ c y, |m.muW c y| ≤ B ∧ ‖y‖ ^ 2 * |m.muW c y| ≤ B
    ∧ ‖y‖ * ‖fderiv ℝ (m.muW c) y‖ ≤ B
  mu_ratio : ∀ ι y, m.mu ι y ≤ ratio * |m.dop P ι y|
  ratio_nonneg : 0 ≤ ratio
  convD_smooth : ∀ c, ContDiff ℝ 2 (m.convD c)
  convZ_smooth : ∀ c, ContDiff ℝ 2 (m.convZ c)
  convD_nonneg : ∀ c y, 0 ≤ m.convD c y
  convD_decay : ∃ B, ∀ c y, ∀ j ≤ 2, ‖y‖ ^ j * ‖iteratedFDeriv ℝ j (m.convD c) y‖ ≤ B
  convZ_decay : ∃ B, ∀ c y, ∀ j ≤ 2, (1 + ‖y‖) ^ j * ‖iteratedFDeriv ℝ j (m.convZ c) y‖ ≤ B
  share1_nonneg : ∀ c y, 0 ≤ m.share1 c y
  share1_pos : ∀ ι y, 0 < m.eps ι y + m.epsGrad ι y → 0 < m.share1 (m.classOf ι) y
  share2_pos : ∀ y, 0 < m.share2 y
  share4_pos : ∀ y, 0 < m.share4 y
  len_pos : ∀ y, 0 < m.len y
  len2_pos : ∀ y, 0 < m.len2 y
  share4_bounded : ∃ B, ∀ y, m.share4 y ≤ B
  len_bounded : ∃ B, ∀ y, b.waveVortGrad y * m.len y ≤ B ∧ ‖y‖ ^ 2 * b.waveVortGrad y / m.len y ≤ B
  len2_bounded : ∃ B, ∀ y, m.len2 y * b.wave2 y * epsSup ≤ B ∧ ‖y‖ ^ 2 * b.wave2 y * epsSup / m.len2 y ≤ B
  eta_pos : ∀ c, 0 < m.eta c
  etaMin_pos : 0 < m.etaMin
  etaMin_le : ∀ c, m.etaMin ≤ m.eta c
  conv_le : ∀ ι y, m.convD (m.classOf ι) y ≤ 1 - m.shareHat ι y

end ModeWeights

def gradField (W : ℝ → Space → Space) : ℝ → Space → (Space →L[ℝ] Space) :=
  fun σ y => fderiv ℝ (W σ) y

def secondDerivField (W : ℝ → Space → Space) : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space) :=
  fun σ y => fderiv ℝ (fun x => fderiv ℝ (W σ) x) y

def symPartForm (G : Space →L[ℝ] Space) (u : Space) : ℝ := inner ℝ u (G u)

structure FlowBounds.IsValid {C : Type} (b : FlowBounds C) (m : ModeWeights C)
    (W : ℝ → Space → Space) : Prop where
  harmonics : ∀ σ y i, W σ y i = (modeVel (0, 0) W σ y i).re
    + ∑ α ∈ m.waves, (modeVel α W σ y i).re
  perpSpeed_ge : ∀ c y, ‖relativeVelocity W (m.rate c) y‖ ≤ b.perpSpeed c y
  meanVort_ge : ∀ y, ‖curlVec (fderiv ℝ (meanField W) y)‖ ≤ b.meanVort y
  meanVortGrad_ge : ∀ y, ‖fderiv ℝ (fun x => curlVec (fderiv ℝ (meanField W) x)) y‖ ≤ b.meanVortGrad y
  meanStretch_ge : ∀ y u, symPartForm (fderiv ℝ (meanField W) y) u ≤ b.meanStretch y * ‖u‖ ^ 2
  meanGrad_ge : ∀ y, ‖fderiv ℝ (meanField W) y‖ ≤ b.meanGrad y
  wave0_ge : ∀ σ y, ∑ α ∈ m.waves, Real.sqrt (cnormSq (modeVel α W σ y)) ≤ b.wave0 y
  wave1_ge : ∀ σ y, ∑ α ∈ m.waves, Real.sqrt (cnormSq (modeGrad α (gradField W) σ y)) ≤ b.wave1 y
  waveVort_ge : ∀ σ y, ∑ α ∈ m.waves,
    Real.sqrt (cnormSq (curlOfGrad (modeGrad α (gradField W) σ y))) ≤ b.waveVort y
  wave2_ge : ∀ σ y, ∑ α ∈ m.waves,
    Real.sqrt (cnormSq (curlGradOfSecondDeriv (modeSecondDeriv α (secondDerivField W) σ y))) ≤ b.wave2 y
  waveStretch_ge : ∀ σ φ y u,
    |symPartForm (fderiv ℝ (W σ) (axialRot φ y) - fderiv ℝ (meanField W) (axialRot φ y)) u|
      ≤ b.waveStretch y * ‖u‖ ^ 2
  waveVortGrad_ge : ∀ σ φ y, ‖fderiv ℝ (fun x => curlVec (fderiv ℝ (W σ) x)) (axialRot φ y)
      - fderiv ℝ (fun x => curlVec (fderiv ℝ (meanField W) x)) (axialRot φ y)‖ ≤ b.waveVortGrad y

def IsPeriodicTestField (ψ : ℝ → Space → Space) : Prop :=
  ContDiff ℝ ∞ (fun z : ℝ × Space => ψ z.1 z.2) ∧ IsTimePeriodic ψ ∧
    (∃ R, ∀ σ y, R < ‖y‖ → ψ σ y = 0) ∧ ∀ σ y, divergenceAt (ψ σ) y = 0

def IsPeriodicTestPotential (q : ℝ → Space → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun z : ℝ × Space => q z.1 z.2) ∧ IsTimePeriodic q ∧
    ∃ R, ∀ σ y, R < ‖y‖ → q σ y = 0

def cdot (x z : Fin 3 → ℂ) : ℂ := ∑ i, x i * (starRingEnd ℂ) (z i)

def cdotMat (x z : Fin 3 × Fin 3 → ℂ) : ℂ := ∑ i, x i * (starRingEnd ℂ) (z i)

namespace ModeWeights

variable {C : Type} (m : ModeWeights C) (P : ℝ) (b : FlowBounds C) (w : Space → ℝ)

def IsMultiplierField (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (M : ℝ → Space → Space) : Prop :=
  AEStronglyMeasurable (fun z : ℝ × Space => M z.1 z.2) volume ∧ IsTimePeriodic M ∧
    periodLIntegral (fun σ y => ‖M σ y‖ ^ 2) < ⊤ ∧
    (∀ q, IsPeriodicTestPotential q →
      ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (M σ y) (gradientAt (q σ) y) = 0) ∧
    ∀ ψ, IsPeriodicTestField ψ →
      ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (M σ y) (ψ σ y) =
        (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (-secondDerivTrace (H σ y)) (ψ σ y))
          + ∑' ι : ℤ × ℤ, ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y,
            ((Complex.I * (m.epsW (m.classOf ι) y : ℂ)
                * cdot (curlOfGrad (modeGrad ι G σ y)) (curlOfGrad (modeGrad ι (gradField ψ) σ y))).re
              + (Complex.I * (m.muW (m.classOf ι) y : ℂ) * cdot (modeVel ι v σ y) (modeVel ι ψ σ y)).re)

def densityPos (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (W : ℝ → Space → Space) (σ : ℝ) (y : Space) :
    ℝ≥0∞ :=
  (∑' ι : ℤ × ℤ, ENNReal.ofReal (m.modeTerm P b w v G H ι σ y)) + ENNReal.ofReal (stretchForm W v G σ y)

def densityNeg (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (W : ℝ → Space → Space) (σ : ℝ) (y : Space) :
    ℝ≥0∞ :=
  (∑' ι : ℤ × ℤ, ENNReal.ofReal (-m.modeTerm P b w v G H ι σ y))
    + ENNReal.ofReal (-stretchForm W v G σ y)

def multiplierConstant (w₀ epsSup epsGradSup ratio : ℝ) : ℝ :=
  Real.sqrt ((1 + epsSup + epsGradSup / Real.sqrt w₀) ^ 2 / m.c + ratio / m.cμ)

def multiplierGap {k : ℕ} (act : Fin k → ℝ → Space → Space) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (κ : Fin k → ℝ) (F M : ℝ → Space → Space) : ℝ :=
  periodPairing F M - m.c * weightedEnergy w G H - m.cμ * (m.frequencySeminormSq P v).toReal
    - ∑ i, κ i * periodPairing (act i) M

def diagonalDensity (θc A B Cc x2 x1 x0 : ℝ) : ℝ := θc * x2 ^ 2 + A * x1 ^ 2 + B * x0 ^ 2 - Cc * x1 * x0

theorem diagonalDensity_nonneg {θc A B Cc : ℝ} (hθ : 0 ≤ θc) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : Cc ^ 2 ≤ 4 * A * B) (x2 x1 x0 : ℝ) : 0 ≤ diagonalDensity θc A B Cc x2 x1 x0 := by
  unfold diagonalDensity
  rcases eq_or_lt_of_le hA with h | h
  · subst h
    have : Cc = 0 := by nlinarith [sq_nonneg Cc]
    subst this
    nlinarith [mul_nonneg hθ (sq_nonneg x2), mul_nonneg hB (sq_nonneg x0)]
  · have key : 0 ≤ 4 * A * (A * x1 ^ 2 + B * x0 ^ 2 - Cc * x1 * x0) := by
      nlinarith [sq_nonneg (2 * A * x1 - Cc * x0), mul_nonneg (sub_nonneg.2 hC) (sq_nonneg x0)]
    have : 0 ≤ A * x1 ^ 2 + B * x0 ^ 2 - Cc * x1 * x0 := by
      by_contra hne
      have hne' := lt_of_not_ge hne
      nlinarith
    nlinarith [mul_nonneg hθ (sq_nonneg x2)]

theorem azimuthalDensity_nonneg {θc A B Cc kk r α : ℝ}
    (hθ : 0 ≤ θc) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hA' : 0 ≤ A + θc * (kk - 2) ^ 2 / r ^ 2)
    (hB' : 0 ≤ B + α * (A + θc * (kk - 2) ^ 2 / r ^ 2) * (kk - 1) ^ 2 / r ^ 2)
    (hC : Cc ^ 2 ≤ 4 * (1 - α) * (A + θc * (kk - 2) ^ 2 / r ^ 2)
      * (B + α * (A + θc * (kk - 2) ^ 2 / r ^ 2) * (kk - 1) ^ 2 / r ^ 2))
    {x2 x1 x0 : ℝ}
    (hg1 : (kk - 1) ^ 2 / r ^ 2 * x0 ^ 2 ≤ x1 ^ 2) (hg2 : (kk - 2) ^ 2 / r ^ 2 * x1 ^ 2 ≤ x2 ^ 2) :
    0 ≤ diagonalDensity θc A B Cc x2 x1 x0 := by
  have e2 : θc * (kk - 2) ^ 2 / r ^ 2 = θc * ((kk - 2) ^ 2 / r ^ 2) := by ring
  have e1 : ∀ u : ℝ, u * (kk - 1) ^ 2 / r ^ 2 = u * ((kk - 1) ^ 2 / r ^ 2) := fun u => by ring
  rw [e2] at hA' hB' hC
  rw [e1] at hB' hC
  generalize (kk - 2) ^ 2 / r ^ 2 = q2 at hA' hB' hC hg2
  generalize (kk - 1) ^ 2 / r ^ 2 = q1 at hB' hC hg1
  have key := diagonalDensity_nonneg (θc := 0) (A := (1 - α) * (A + θc * q2))
    (B := B + α * (A + θc * q2) * q1) (Cc := Cc) (le_refl (0 : ℝ))
    (mul_nonneg (sub_nonneg.2 hα1) hA') hB' (by nlinarith [hC]) x2 x1 x0
  unfold diagonalDensity at key ⊢
  have k1 : θc * (q2 * x1 ^ 2) ≤ θc * x2 ^ 2 := mul_le_mul_of_nonneg_left hg2 hθ
  have k2 : α * (A + θc * q2) * (q1 * x0 ^ 2) ≤ α * (A + θc * q2) * x1 ^ 2 :=
    mul_le_mul_of_nonneg_left hg1 (mul_nonneg hα0 hA')
  nlinarith [key, k1, k2]

def stretchCharge (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space)) (ι : ℤ × ℤ)
    (σ : ℝ) (y : Space) : ℝ :=
  (b.meanStretch y + b.waveStretch y) * cnormSq (curlOfGrad (modeGrad ι G σ y))
    + (Real.sqrt 2 + 1 / 2) * b.meanVortGrad y * Real.sqrt (cnormSq (modeVel ι v σ y))
        * Real.sqrt (cnormSq (modeGrad ι G σ y))
    + (1 / 2) * (Real.sqrt 2 + 1 / 2) * b.waveVortGrad y
        * (m.len y * cnormSq (modeGrad ι G σ y) + cnormSq (modeVel ι v σ y) / m.len y)

theorem le_of_ennreal_bounds {X Y : ℝ} {Dp Dn : ℝ≥0∞} (hn : Dn < ⊤)
    (h1 : Dp + ENNReal.ofReal (-X) ≤ ENNReal.ofReal X + Dn)
    (h2 : ENNReal.ofReal Y + Dn ≤ Dp + ENNReal.ofReal (-Y)) : Y ≤ X := by
  have hp : Dp < ⊤ := lt_of_le_of_lt (le_trans le_self_add h1)
    (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, hn⟩)
  rw [← ENNReal.ofReal_toReal hp.ne, ← ENNReal.ofReal_toReal hn.ne] at h1 h2
  have hp0 : 0 ≤ Dp.toReal := ENNReal.toReal_nonneg
  have hn0 : 0 ≤ Dn.toReal := ENNReal.toReal_nonneg
  rcases le_total X 0 with hX | hX <;> rcases le_total Y 0 with hY | hY
  · rw [ENNReal.ofReal_of_nonpos hX, ← ENNReal.ofReal_add hp0 (by linarith), zero_add,
      ENNReal.ofReal_le_ofReal_iff hn0] at h1
    rw [ENNReal.ofReal_of_nonpos hY, zero_add, ← ENNReal.ofReal_add hp0 (by linarith),
      ENNReal.ofReal_le_ofReal_iff (by linarith)] at h2
    linarith
  · rw [ENNReal.ofReal_of_nonpos hX, ← ENNReal.ofReal_add hp0 (by linarith), zero_add,
      ENNReal.ofReal_le_ofReal_iff hn0] at h1
    rw [ENNReal.ofReal_of_nonpos (by linarith : -Y ≤ 0), add_zero, ← ENNReal.ofReal_add hY hn0,
      ENNReal.ofReal_le_ofReal_iff hp0] at h2
    linarith
  · rw [ENNReal.ofReal_of_nonpos (by linarith : -X ≤ 0), add_zero, ← ENNReal.ofReal_add hX hn0,
      ENNReal.ofReal_le_ofReal_iff (by linarith)] at h1
    linarith
  · rw [ENNReal.ofReal_of_nonpos (by linarith : -X ≤ 0), add_zero, ← ENNReal.ofReal_add hX hn0,
      ENNReal.ofReal_le_ofReal_iff (by linarith)] at h1
    rw [ENNReal.ofReal_of_nonpos (by linarith : -Y ≤ 0), add_zero, ← ENNReal.ofReal_add hY hn0,
      ENNReal.ofReal_le_ofReal_iff hp0] at h2
    linarith

end ModeWeights

structure EpsPiece where
  modes : Set (ℤ × ℤ)
  frame : ℝ
  wt : Space → ℝ
  share1 : Space → ℝ
  share2 : Space → ℝ
  len : Space → ℝ
  t0 : Space → ℝ
  t1 : Space → ℝ
  t2 : Space → ℝ
  t3 : Space → ℝ
  scale : Space → ℝ
  speed : Space → ℝ

structure MuPiece where
  modes : Set (ℤ × ℤ)
  frame : ℝ
  wt : Space → ℝ
  share : Space → ℝ
  t4 : Space → ℝ
  eta : ℝ
  speed : Space → ℝ

structure HarmonicBounds where
  harmonics : Finset (ℤ × ℤ)
  ampW : ℤ × ℤ → Space → ℝ
  ampGradW : ℤ × ℤ → Space → ℝ
  ampVort : ℤ × ℤ → Space → ℝ
  ampGradVort : ℤ × ℤ → Space → ℝ
  supVort : Space → ℝ
  supGradVort : Space → ℝ

structure PieceWeights (C : Type) (nE nM : ℕ) where
  classOf : ℤ × ℤ → C
  convD : C → Space → ℝ
  convZ : C → Space → ℝ
  epsP : Fin nE → EpsPiece
  muP : Fin nM → MuPiece
  c : ℝ
  cμ : ℝ

namespace PieceWeights

open Classical in
def sgn (T : Set (ℤ × ℤ)) (ι : ℤ × ℤ) : ℝ := if ι ∈ T then 1 else if -ι ∈ T then -1 else 0

def inPiece (T : Set (ℤ × ℤ)) (ι : ℤ × ℤ) : Prop := ι ∈ T ∨ -ι ∈ T

open Classical in
def fwdSum (h : HarmonicBounds) (T : Set (ℤ × ℤ)) (amp : ℤ × ℤ → Space → ℝ) (ι : ℤ × ℤ) (y : Space) : ℝ :=
  ∑ β ∈ h.harmonics, if ι + β ∈ T then amp β y else 0

open Classical in
def backSum (h : HarmonicBounds) (T : Set (ℤ × ℤ)) (amp : ℤ × ℤ → Space → ℝ) (ι : ℤ × ℤ) (y : Space) : ℝ :=
  ∑ β ∈ h.harmonics, if ι - β ∈ T then 0 else amp β y

open Classical in
def inward (h : HarmonicBounds) (T : Set (ℤ × ℤ)) (amp : ℤ × ℤ → Space → ℝ) (ι : ℤ × ℤ) (y : Space) : ℝ :=
  if ι ∈ T then backSum h T amp ι y else if -ι ∈ T then backSum h T amp (-ι) y else 0

open Classical in
def outward (h : HarmonicBounds) (T : Set (ℤ × ℤ)) (amp : ℤ × ℤ → Space → ℝ) (ι : ℤ × ℤ) (y : Space) : ℝ :=
  (if ι ∈ T then 0 else fwdSum h T amp ι y) + (if -ι ∈ T then 0 else fwdSum h T amp (-ι) y)

def harmonicSum (h : HarmonicBounds) (y : Space) : ℝ := ∑ β ∈ h.harmonics, h.ampGradW β y

def frameFreq (P a : ℝ) (ι : ℤ × ℤ) : ℝ := 2 * Real.pi * ι.1 / P + a * ι.2

variable {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds)
  (w : Space → ℝ)

def wtGrad (f : Space → ℝ) (y : Space) : ℝ := ‖fderiv ℝ f y‖

open Classical in
def shareHat (ι : ℤ × ℤ) (y : Space) : ℝ :=
  ∑ β : Fin nE, ((m.epsP β).share1 y * ModeWeights.ind (inPiece (m.epsP β).modes ι)
      * ModeWeights.ind (0 < (m.epsP β).wt y + wtGrad (m.epsP β).wt y)
    + (m.epsP β).share2 y * ModeWeights.ind (0 < (m.epsP β).wt y)
      * outward h (m.epsP β).modes h.ampW ι y / (m.epsP β).scale y)

open Classical in
def coefA (ι : ℤ × ℤ) (y : Space) : ℝ :=
  1 / 4 + (∑ β : Fin nE, ModeWeights.ind (inPiece (m.epsP β).modes ι) *
      ((m.epsP β).wt y * |frameFreq P (m.epsP β).frame ι|
        - ((m.epsP β).wt y * (m.epsP β).speed y + wtGrad (m.epsP β).wt y) ^ 2 / (4 * (m.epsP β).share1 y)
        - (m.epsP β).wt y ^ 2 * (m.epsP β).scale y * inward h (m.epsP β).modes h.ampW ι y
            / (4 * (m.epsP β).share2 y)
        - (m.epsP β).wt y * (|(m.epsP β).frame| + (1 / 2) * (1 + (m.epsP β).t0 y) * h.supVort y
          + (1 / 2) * (m.epsP β).len y * h.supGradVort y
          + (1 / 2) * (m.epsP β).t1 y * inward h (m.epsP β).modes h.ampGradW ι y
          + (1 / 2) * (m.epsP β).t2 y * inward h (m.epsP β).modes h.ampGradVort ι y
          + (1 / 2) * (m.epsP β).t3 y * inward h (m.epsP β).modes h.ampVort ι y)))
    - ∑ β : Fin nE, (m.epsP β).wt y * outward h (m.epsP β).modes h.ampGradW ι y / (2 * (m.epsP β).t1 y)

open Classical in
def coefAA (ι : ℤ × ℤ) (y : Space) : ℝ :=
  m.convZ (m.classOf ι) y - ModeWeights.secondDerivNorm (m.convD (m.classOf ι)) y - m.c * w y
    - (∑ β : Fin nE, (m.epsP β).wt y * (ModeWeights.ind (inPiece (m.epsP β).modes ι) * h.supVort y
        / (2 * (m.epsP β).t0 y) + outward h (m.epsP β).modes h.ampVort ι y / (2 * (m.epsP β).t3 y)))
    - ∑ β : Fin nM, (ModeWeights.ind (inPiece (m.muP β).modes ι)
        * ModeWeights.ind (0 < (m.muP β).wt y + wtGrad (m.muP β).wt y) * (m.muP β).share y
        + (m.muP β).wt y * outward h (m.muP β).modes h.ampW ι y / (2 * (m.muP β).t4 y))

open Classical in
def coefB (ι : ℤ × ℤ) (y : Space) : ℝ :=
  -ModeWeights.secondDerivNorm (m.convZ (m.classOf ι)) y
    - (∑ β : Fin nE, (m.epsP β).wt y * (ModeWeights.ind (inPiece (m.epsP β).modes ι) * h.supGradVort y
        / (2 * (m.epsP β).len y) + outward h (m.epsP β).modes h.ampGradVort ι y / (2 * (m.epsP β).t2 y)))
    + (∑ β : Fin nM, ModeWeights.ind (inPiece (m.muP β).modes ι) *
        ((1 - m.cμ) * (m.muP β).wt y * |frameFreq P (m.muP β).frame ι|
          - ((m.muP β).wt y * (m.muP β).speed y + wtGrad (m.muP β).wt y) ^ 2 / (4 * (m.muP β).share y)
          - (m.muP β).wt y * |(m.muP β).frame|
          - (1 / 2) * (m.muP β).t4 y * (m.muP β).wt y * inward h (m.muP β).modes h.ampW ι y
          - (1 / 2) * (m.muP β).eta * (m.muP β).wt y ^ 2
          - harmonicSum h y * (harmonicSum h y - inward h (m.muP β).modes h.ampGradW ι y) / (2 * (m.muP β).eta)))
    - ∑ β : Fin nM, harmonicSum h y * outward h (m.muP β).modes h.ampGradW ι y / (2 * (m.muP β).eta)

def modeDensity (ι : ℤ × ℤ) (y : Space) (x2 xc x1 xo x0 : ℝ) : ℝ :=
  (m.convD (m.classOf ι) y - m.c) * x2 ^ 2 + (1 - m.shareHat h ι y - m.convD (m.classOf ι) y) * xc ^ 2
    + (m.coefA P h ι y - m.convZ (m.classOf ι) y) * xo ^ 2 + m.coefAA h w ι y * x1 ^ 2
    + m.coefB P h ι y * x0 ^ 2

def modeTerm (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  m.modeDensity P h w ι y (Real.sqrt (cnormSq (modeSecondDeriv ι H σ y)))
    (Real.sqrt (cnormSq (curlGradOfSecondDeriv (modeSecondDeriv ι H σ y))))
    (Real.sqrt (cnormSq (modeGrad ι G σ y))) (Real.sqrt (cnormSq (curlOfGrad (modeGrad ι G σ y))))
    (Real.sqrt (cnormSq (modeVel ι v σ y)))

def seminormSq (v : ℝ → Space → Space) : ℝ≥0∞ :=
  ∑ β : Fin nM, ∑' ι : ℤ × ℤ, ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
    ENNReal.ofReal (|sgn (m.muP β).modes ι| * |frameFreq P (m.muP β).frame ι| * (m.muP β).wt y
      * cnormSq (modeVel ι v σ y))

def IsMultiplierField (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (M : ℝ → Space → Space) : Prop :=
  AEStronglyMeasurable (fun z : ℝ × Space => M z.1 z.2) volume ∧ IsTimePeriodic M ∧
    periodLIntegral (fun σ y => ‖M σ y‖ ^ 2) < ⊤ ∧
    (∀ q, IsPeriodicTestPotential q →
      ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (M σ y) (gradientAt (q σ) y) = 0) ∧
    ∀ ψ, IsPeriodicTestField ψ →
      ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (M σ y) (ψ σ y) =
        (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (-secondDerivTrace (H σ y)) (ψ σ y))
          + ∑' ι : ℤ × ℤ, ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y,
            ((∑ β : Fin nE, (Complex.I * ((sgn (m.epsP β).modes ι * (m.epsP β).wt y : ℝ) : ℂ)
                * cdot (curlOfGrad (modeGrad ι G σ y)) (curlOfGrad (modeGrad ι (gradField ψ) σ y))).re)
              + ∑ β : Fin nM, (Complex.I * ((sgn (m.muP β).modes ι * (m.muP β).wt y : ℝ) : ℂ)
                * cdot (modeVel ι v σ y) (modeVel ι ψ σ y)).re)

def densityPos (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (W : ℝ → Space → Space) (σ : ℝ) (y : Space) :
    ℝ≥0∞ :=
  (∑' ι : ℤ × ℤ, ENNReal.ofReal (m.modeTerm P h w v G H ι σ y)) + ENNReal.ofReal (stretchForm W v G σ y)

def densityNeg (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (W : ℝ → Space → Space) (σ : ℝ) (y : Space) :
    ℝ≥0∞ :=
  (∑' ι : ℤ × ℤ, ENNReal.ofReal (-m.modeTerm P h w v G H ι σ y))
    + ENNReal.ofReal (-stretchForm W v G σ y)

def multiplierGap {k : ℕ} (act : Fin k → ℝ → Space → Space) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (κ : Fin k → ℝ) (F M : ℝ → Space → Space) : ℝ :=
  periodPairing F M - m.c * weightedEnergy w G H - m.cμ * (m.seminormSq P v).toReal
    - ∑ i, κ i * periodPairing (act i) M

structure IsAdmissible (W : ℝ → Space → Space) (w₀ epsSup epsGradSup ratio : ℝ) : Prop where
  finite_classes : Finite C
  c_pos : 0 < m.c
  c_lt_one : m.c < 1
  cμ_pos : 0 < m.cμ
  cμ_lt_one : m.cμ < 1
  period_pos : 0 < P
  weight_pos : 0 < w₀
  weight_lower : ∀ y, w₀ ≤ w y
  weight_measurable : Measurable w
  weight_axi : IsAxisymmetric w
  harmonics_neg : ∀ β ∈ h.harmonics, -β ∈ h.harmonics
  harmonics_zero : (0, 0) ∈ h.harmonics
  harmonics_span : ∀ σ y i, W σ y i = ∑ β ∈ h.harmonics, (modeVel β W σ y i).re
  ampW_ge : ∀ β ∈ h.harmonics, ∀ σ y, Real.sqrt (cnormSq (modeVel β W σ y)) ≤ h.ampW β y
  ampGradW_ge : ∀ β ∈ h.harmonics, ∀ σ y,
    Real.sqrt (cnormSq (modeGrad β (gradField W) σ y)) ≤ h.ampGradW β y
  ampVort_ge : ∀ β ∈ h.harmonics, ∀ σ y,
    Real.sqrt (cnormSq (curlOfGrad (modeGrad β (gradField W) σ y))) ≤ h.ampVort β y
  ampGradVort_ge : ∀ β ∈ h.harmonics, ∀ σ y,
    Real.sqrt (cnormSq (curlGradOfSecondDeriv (modeSecondDeriv β (secondDerivField W) σ y))) ≤ h.ampGradVort β y
  supVort_ge : ∀ σ φ y, ‖curlVec (fderiv ℝ (W σ) (axialRot φ y))‖ ≤ h.supVort y
  supGradVort_ge : ∀ σ φ y,
    ‖fderiv ℝ (fun x => curlVec (fderiv ℝ (W σ) x)) (axialRot φ y)‖ ≤ h.supGradVort y
  epsSpeed_ge : ∀ β σ φ y, ‖W σ (axialRot φ y) + (1 / 2 : ℝ) • axialRot φ y
    - (m.epsP β).frame • (-(axialRot φ y 1) • unitVector 0 + axialRot φ y 0 • unitVector 1)‖
      ≤ (m.epsP β).speed y
  muSpeed_ge : ∀ β σ φ y, ‖W σ (axialRot φ y) + (1 / 2 : ℝ) • axialRot φ y
    - (m.muP β).frame • (-(axialRot φ y 1) • unitVector 0 + axialRot φ y 0 • unitVector 1)‖
      ≤ (m.muP β).speed y
  eps_oneSided : ∀ β, ∃ Ωs > 0, ∀ ι ∈ (m.epsP β).modes, Ωs ≤ frameFreq P (m.epsP β).frame ι
  mu_oneSided : ∀ β, ∃ Ωs > 0, ∀ ι ∈ (m.muP β).modes, Ωs ≤ frameFreq P (m.muP β).frame ι
  mu_ratio : ∀ y ι, (∑ β : Fin nM, |sgn (m.muP β).modes ι| * (m.muP β).wt y) ^ 2
    ≤ ratio * ∑ β : Fin nM, |sgn (m.muP β).modes ι| * |frameFreq P (m.muP β).frame ι| * (m.muP β).wt y
  ratio_nonneg : 0 ≤ ratio
  eps_wt_nonneg : ∀ β y, 0 ≤ (m.epsP β).wt y
  mu_wt_nonneg : ∀ β y, 0 ≤ (m.muP β).wt y
  eps_increment : ∀ β, ∃ K, LipschitzWith K (m.epsP β).wt
  mu_increment : ∀ β, ∃ K, LipschitzWith K (m.muP β).wt
  eps_axi : ∀ β, IsAxisymmetric (m.epsP β).wt
  mu_axi : ∀ β, IsAxisymmetric (m.muP β).wt
  eps_sum_le : ∀ y, ∑ β : Fin nE, (m.epsP β).wt y ≤ epsSup
  eps_grad_sum_le : ∀ y, ∑ β : Fin nE, wtGrad (m.epsP β).wt y ≤ epsGradSup
  eps_decay : ∃ B, ∀ β y, ‖y‖ * (m.epsP β).wt y ≤ B
  mu_decay : ∃ B, ∀ β y, (m.muP β).wt y ≤ B ∧ ‖y‖ ^ 2 * (m.muP β).wt y ≤ B
    ∧ ‖y‖ * wtGrad (m.muP β).wt y ≤ B
  eps_free_pos : ∀ β y, 0 < (m.epsP β).share1 y ∧ 0 < (m.epsP β).share2 y ∧ 0 < (m.epsP β).len y
    ∧ 0 < (m.epsP β).t0 y ∧ 0 < (m.epsP β).t1 y ∧ 0 < (m.epsP β).t2 y ∧ 0 < (m.epsP β).t3 y
    ∧ 0 < (m.epsP β).scale y
  mu_free_pos : ∀ β y, 0 < (m.muP β).share y ∧ 0 < (m.muP β).t4 y
  mu_eta_pos : ∀ β, 0 < (m.muP β).eta
  eps_free_measurable : ∀ β, Measurable (m.epsP β).share1 ∧ Measurable (m.epsP β).share2
    ∧ Measurable (m.epsP β).len ∧ Measurable (m.epsP β).t0 ∧ Measurable (m.epsP β).t1
    ∧ Measurable (m.epsP β).t2 ∧ Measurable (m.epsP β).t3 ∧ Measurable (m.epsP β).scale
  mu_free_measurable : ∀ β, Measurable (m.muP β).share ∧ Measurable (m.muP β).t4
  eps_free_axi : ∀ β, IsAxisymmetric (m.epsP β).share1 ∧ IsAxisymmetric (m.epsP β).share2
    ∧ IsAxisymmetric (m.epsP β).len ∧ IsAxisymmetric (m.epsP β).t0 ∧ IsAxisymmetric (m.epsP β).t1
    ∧ IsAxisymmetric (m.epsP β).t2 ∧ IsAxisymmetric (m.epsP β).t3 ∧ IsAxisymmetric (m.epsP β).scale
  mu_free_axi : ∀ β, IsAxisymmetric (m.muP β).share ∧ IsAxisymmetric (m.muP β).t4
  convD_even : ∀ ι y, m.convD (m.classOf (-ι)) y = m.convD (m.classOf ι) y
  convZ_even : ∀ ι y, m.convZ (m.classOf (-ι)) y = m.convZ (m.classOf ι) y
  convD_smooth : ∀ c, ContDiff ℝ 2 (m.convD c)
  convZ_smooth : ∀ c, ContDiff ℝ 2 (m.convZ c)
  convD_nonneg : ∀ c y, 0 ≤ m.convD c y
  convD_axi : ∀ c, IsAxisymmetric (m.convD c)
  convZ_axi : ∀ c, IsAxisymmetric (m.convZ c)
  convD_decay : ∃ B, ∀ c y, ∀ j ≤ 2, ‖y‖ ^ j * ‖iteratedFDeriv ℝ j (m.convD c) y‖ ≤ B
  convZ_decay : ∃ B, ∀ c y, ∀ j ≤ 2, (1 + ‖y‖) ^ j * ‖iteratedFDeriv ℝ j (m.convZ c) y‖ ≤ B
  conv_le : ∀ ι y, m.convD (m.classOf ι) y ≤ 1 - m.shareHat h ι y

end PieceWeights

end Breakdown
end
end

/- Breakdown.Cert.ExtendedStatement -/
section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

def rowNorm {m : ℕ} (e : Fin m → ℝ → Space → Space) (τ : Fin m → ℝ) (F : ℝ → Space → Space) : ℝ :=
  Real.sqrt (∑ a, τ a * periodPairing F (e a) ^ 2)

def weakDefectField {k : ℕ} (P : ℝ) (W : ℝ → Space → Space)
    (Hs : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space)
    (b : Fin k → ℝ → Space → Space) (lam : Fin k → ℝ) (σ : ℝ) (y : Space) : Space :=
  (1 / P) • deriv (fun s => W s y) σ + (1 / 2 : ℝ) • W σ y + (1 / 2 : ℝ) • fderiv ℝ (W σ) y y
    - secondDerivTrace (Hs σ y) + advectionAt (W σ) y + ∑ i, lam i • b i σ y + g σ y

structure ExtendedCertificateData (k : ℕ) where
  symmetries : Set Symmetry
  period : (Fin k → ℝ) → ℝ
  profile : (Fin k → ℝ) → ℝ → Space → Space
  profileSecondDeriv : (Fin k → ℝ) → ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)
  pressureGrad : (Fin k → ℝ) → ℝ → Space → Space
  multiplier : (Fin k → ℝ) → Fin k → ℝ
  target : (Fin k → ℝ) → Fin k → ℝ
  actuator : Fin k → ℝ → Space → Space
  pin : Fin k → ℝ → Space → (Space →L[ℝ] Space)
  multiplierWeight : ℝ
  model : (Fin k → ℝ) → ℝ → Space → Space
  gapSize : ℝ
  formShift : ℝ
  rowCount : ℕ
  rowField : Fin rowCount → ℝ → Space → Space
  rowWeight : Fin rowCount → ℝ
  rowBound : ℝ
  weight : ℝ
  weightFn : Space → ℝ
  weightMax : ℝ
  coerciveL2 : ℝ
  coercivePin : ℝ
  coerciveTotal : ℝ
  decay : ℝ
  periodMax : ℝ
  twist : ℕ
  actuatorBound : ℝ
  modelFormBound : ℝ
  formBound : ℝ
  defectBound : (Fin k → ℝ) → ℝ
  defectRowBound : (Fin k → ℝ) → ℝ
  defectMax : ℝ
  sizeBound : ℝ
  supBound : ℝ
  frame : Matrix (Fin k) (Fin k) ℝ
  scale : Fin k → ℝ
  radius : Fin k → ℝ
  stiffRadius : ℝ
  adjointSet : Finset (Fin k)
  adjoint : Fin k → (Fin k → ℝ) → ℝ → Space → Space
  coupling : (Fin k → ℝ) → Matrix (Fin k) (Fin k) ℝ
  adjointDefect : Fin k → ℝ
  adjointL2 : Fin k → ℝ
  adjointQuad : Fin k → ℝ
  adjointOffset : Fin k → ℝ
  stiffNorm : ℝ
  stiffOffset : ℝ

namespace ExtendedCertificateData

variable {k : ℕ} (d : ExtendedCertificateData k)

def params : Set (Fin k → ℝ) :=
  {q | (∀ j ∈ d.adjointSet, |q j| ≤ d.radius j) ∧
    ∑ j ∈ d.adjointSetᶜ, (d.scale j * q j) ^ 2 ≤ d.stiffRadius ^ 2}

def transferLoss : ℝ := (d.coerciveL2 + d.rowBound) * d.gapSize

def rows (F : ℝ → Space → Space) : ℝ := rowNorm d.rowField d.rowWeight F

def defect (q : Fin k → ℝ) : ℝ → Space → Space :=
  weakDefectField (d.period q) (d.profile q) (d.profileSecondDeriv q) (d.pressureGrad q) d.actuator
    (d.multiplier q)

def targetGap (q : Fin k → ℝ) (i : Fin k) : ℝ :=
  d.target q i - pinValue (d.pin i) (fun σ y => fderiv ℝ (d.profile q σ) y)

def adjustedMultiplier (q : Fin k → ℝ) (j : Fin k) : ℝ :=
  ∑ i, d.frame i j * d.multiplier q i - periodPairing (d.defect q) (d.adjoint j q)
    - ∑ l, d.coupling q j l * d.targetGap q l

def actuatorAdjointError (q : Fin k → ℝ) (j : Fin k) : Fin k → ℝ :=
  fun l => periodPairing (d.actuator l) (d.adjoint j q) - d.frame l j

end ExtendedCertificateData

structure IsExtendedCertificate {k : ℕ} (d : ExtendedCertificateData k) : Prop where
  radius_nonneg : ∀ j ∈ d.adjointSet, 0 ≤ d.radius j
  stiffRadius_nonneg : 0 ≤ d.stiffRadius
  scale_ne_zero : ∀ j, d.scale j ≠ 0
  weight_pos : 0 < d.weight
  weightFn_measurable : Measurable d.weightFn
  weightFn_lower : ∀ y, d.weight ≤ d.weightFn y
  weightFn_upper : ∀ y, d.weightFn y ≤ d.weightMax
  weightFn_invariant : ∀ γ ∈ d.symmetries, ∀ y, d.weightFn (γ.1 y) = d.weightFn y
  multiplierWeight_pos : 0 < d.multiplierWeight
  coerciveL2_nonneg : 0 ≤ d.coerciveL2
  coercivePin_nonneg : 0 ≤ d.coercivePin
  rowBound_nonneg : 0 ≤ d.rowBound
  gapSize_nonneg : 0 ≤ d.gapSize
  formShift_nonneg : 0 ≤ d.formShift
  transfer_lt : d.transferLoss < 1
  coerciveTotal_ge : d.coerciveL2 + d.rowBound ≤ (1 - d.transferLoss) * d.coerciveTotal
  coerciveTotal_pos : 0 < d.coerciveTotal
  actuatorBound_nonneg : 0 ≤ d.actuatorBound
  modelFormBound_nonneg : 0 ≤ d.modelFormBound
  formBound_ge : d.modelFormBound + d.formShift ≤ d.formBound
  sizeBound_nonneg : 0 ≤ d.sizeBound
  supBound_pos : 0 < d.supBound
  period_continuous : ContinuousOn d.period d.params
  period_pos : ∀ q ∈ d.params, 0 < d.period q
  period_le : ∀ q ∈ d.params, d.period q ≤ d.periodMax
  twist_pos : 0 < d.twist
  twist_mem : d.twist = 1 ∨ (d.twist = 2 ∧ ∃ Q, (Q, (1 / 2 : ℝ)) ∈ d.symmetries)
  multiplier_continuous : ContinuousOn d.multiplier d.params
  target_continuous : ContinuousOn d.target d.params
  profile_smooth : ContDiff ℝ 1 (fun z : (Fin k → ℝ) × ℝ × Space => d.profile z.1 z.2.1 z.2.2)
  profile_periodic : ∀ q, IsTimePeriodic (d.profile q)
  profile_divergence : ∀ q ∈ d.params, ∀ σ y, divergenceAt (d.profile q σ) y = 0
  profile_decay : ∀ q ∈ d.params, ∀ σ y, ‖d.profile q σ y‖ ≤ d.decay / (1 + ‖y‖) ∧
    ‖fderiv ℝ (d.profile q σ) y‖ ≤ d.decay / (1 + ‖y‖) ^ 2 ∧
    ‖d.profileSecondDeriv q σ y‖ ≤ d.decay / (1 + ‖y‖) ^ 3
  profileSecondDeriv_measurable : ∀ q ∈ d.params,
    AEStronglyMeasurable (fun z : ℝ × Space => d.profileSecondDeriv q z.1 z.2) volume
  profileSecondDeriv_periodic : ∀ q ∈ d.params, IsTimePeriodic (d.profileSecondDeriv q)
  profileSecondDeriv_weak : ∀ q ∈ d.params, ∀ σ, ∀ j : Fin 3,
    IsWeakGradient (fun y => fderiv ℝ (d.profile q σ) y (unitVector j))
      (fun y => (d.profileSecondDeriv q σ y).flip (unitVector j))
  profile_invariant : ∀ q ∈ d.params, ∀ γ ∈ d.symmetries, ∀ σ y,
    d.profile q (σ + γ.2) (γ.1 y) = γ.1 (d.profile q σ y)
  pressureGrad_measurable : ∀ q ∈ d.params,
    AEStronglyMeasurable (fun z : ℝ × Space => d.pressureGrad q z.1 z.2) volume
  pressureGrad_periodic : ∀ q ∈ d.params, IsTimePeriodic (d.pressureGrad q)
  pressureGrad_orthogonal : ∀ q ∈ d.params, ∀ φ, IsSpaceTimeTestField φ →
    ∫ z : ℝ × Space, inner ℝ (d.pressureGrad q z.1 z.2) (φ z.1 z.2) = 0
  actuator_measurable : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => d.actuator i z.1 z.2) volume
  actuator_periodic : ∀ i, IsTimePeriodic (d.actuator i)
  actuator_invariant : ∀ i, ∀ γ ∈ d.symmetries, ∀ᵐ z : ℝ × Space,
    d.actuator i (z.1 + γ.2) (γ.1 z.2) = γ.1 (d.actuator i z.1 z.2)
  actuator_norm : ∑ i, periodLIntegral (fun σ y => ‖d.actuator i σ y‖ ^ 2) ≤
    ENNReal.ofReal (d.actuatorBound ^ 2)
  pin_measurable : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => d.pin i z.1 z.2) volume
  pin_finite : ∀ i, periodLIntegral (fun σ y => matSq (d.pin i σ y)) < ⊤
  model_smooth : ∀ q ∈ d.params, ContDiff ℝ 1 (fun z : ℝ × Space => d.model q z.1 z.2)
  model_periodic : ∀ q ∈ d.params, IsTimePeriodic (d.model q)
  gap_transfer : ∀ q ∈ d.params, ∀ v G H g, IsPerturbation d.symmetries (d.period q) v G H g →
    periodLIntegral (fun σ y => ‖G σ y (d.profile q σ y - d.model q σ y)
      + (fderiv ℝ (d.profile q σ) y - fderiv ℝ (d.model q σ) y) (v σ y)‖ ^ 2) ≤
      ENNReal.ofReal (d.gapSize ^ 2 * weightedEnergy d.weightFn G H)
  form_shift : ∀ q ∈ d.params, ∀ σ w G H, IsProfileField d.symmetries w G H →
    -d.formShift * stationaryEnergy d.weightFn G H ≤
      frozenForm (d.profile q σ) w G H - frozenForm (d.model q σ) w G H
  rowField_measurable : ∀ a, AEStronglyMeasurable (fun z : ℝ × Space => d.rowField a z.1 z.2) volume
  rowField_periodic : ∀ a, IsTimePeriodic (d.rowField a)
  rowField_finite : ∀ a, periodLIntegral (fun σ y => ‖d.rowField a σ y‖ ^ 2) < ⊤
  rowField_orthonormal : ∀ a b, periodPairing (d.rowField a) (d.rowField b) = if a = b then 1 else 0
  rowWeight_nonneg : ∀ a, 0 ≤ d.rowWeight a
  rowWeight_le : ∀ a, d.rowWeight a ≤ d.rowBound ^ 2
  coercive : ∀ q ∈ d.params, ∀ v G H g, IsPerturbation d.symmetries (d.period q) v G H g →
    ∀ (κ : Fin k → ℝ) (F : ℝ → Space → Space),
      AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume → IsTimePeriodic F →
      periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ →
      IsRightSide (d.model q) d.actuator κ v G g F →
      Real.sqrt (weightedEnergy d.weightFn G H + d.multiplierWeight ^ 2 * ∑ i, κ i ^ 2) ≤
        d.coerciveL2 * periodNorm F + d.rows F + d.coercivePin * vecNorm (fun i => pinValue (d.pin i) G)
  frozen_form : ∀ q ∈ d.params, ∀ σ w G H, IsProfileField d.symmetries w G H →
    -d.modelFormBound * stationaryEnergy d.weightFn G H ≤ frozenForm (d.model q σ) w G H
  defect_nonneg : ∀ q ∈ d.params, 0 ≤ d.defectBound q ∧ 0 ≤ d.defectRowBound q
  defect_l2 : ∀ q ∈ d.params,
    periodLIntegral (fun σ y => ‖d.defect q σ y‖ ^ 2) ≤ ENNReal.ofReal (d.defectBound q ^ 2)
  defect_rows : ∀ q ∈ d.params, d.rows (d.defect q) ≤ d.defectRowBound q
  defect_le : ∀ q ∈ d.params, d.defectBound q ≤ d.defectMax
  size : ∀ q ∈ d.params, d.coerciveL2 * d.defectBound q + d.defectRowBound q
    + d.coercivePin * vecNorm (d.targetGap q) ≤ (1 - d.transferLoss) * d.sizeBound
  small_first : 2 * d.coerciveTotal * supBoundFactor d.weight * d.supBound < 1
  small_second : 4 * d.sizeBound ^ 2 * ((1 / d.weight + 2 * (d.periodMax / d.twist) * d.formBound)
      + 2 * (d.periodMax / d.twist) * (d.actuatorBound / d.multiplierWeight)
      + 2 * (d.periodMax / d.twist) / d.coerciveTotal) ≤ d.supBound ^ 2
  small_third : 4 * (1 / d.weight + 2 * (d.periodMax / d.twist) * d.formBound) * d.sizeBound ^ 2
    + 4 * (d.periodMax / d.twist) * d.sizeBound * (d.defectMax
      + 2 * supBoundFactor d.weight * d.sizeBound * d.supBound
      + 2 * (d.actuatorBound / d.multiplierWeight) * d.sizeBound) ≤ d.supBound ^ 2
  frame_unit : IsUnit d.frame
  adjoint_measurable : ∀ j ∈ d.adjointSet, ∀ q ∈ d.params,
    AEStronglyMeasurable (fun z : ℝ × Space => d.adjoint j q z.1 z.2) volume
  adjoint_periodic : ∀ j ∈ d.adjointSet, ∀ q ∈ d.params, IsTimePeriodic (d.adjoint j q)
  adjoint_l2 : ∀ j ∈ d.adjointSet, ∀ q ∈ d.params, ∀ σ,
    ∫⁻ y, ENNReal.ofReal (‖d.adjoint j q σ y‖ ^ 2) ≤ ENNReal.ofReal (d.adjointL2 j ^ 2)
  adjointL2_nonneg : ∀ j ∈ d.adjointSet, 0 ≤ d.adjointL2 j
  adjointDefect_nonneg : ∀ j ∈ d.adjointSet, 0 ≤ d.adjointDefect j
  adjointQuad_nonneg : ∀ j ∈ d.adjointSet, 0 ≤ d.adjointQuad j
  adjoint_quadratic : ∀ j ∈ d.adjointSet, ∀ q ∈ d.params, ∀ v G H g,
    IsPerturbation d.symmetries (d.period q) v G H g →
      |periodPairing (fun σ y => G σ y (v σ y)) (d.adjoint j q)| ≤
        d.adjointQuad j * weightedEnergy d.weightFn G H
  adjoint_defect : ∀ j ∈ d.adjointSet, ∀ q ∈ d.params, ∀ v G H g,
    IsPerturbation d.symmetries (d.period q) v G H g → ∀ F : ℝ → Space → Space,
      AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume → IsTimePeriodic F →
      periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ →
      IsRightSide (d.profile q) d.actuator 0 v G g F →
      |periodPairing F (d.adjoint j q) - ∑ l, d.coupling q j l * pinValue (d.pin l) G| ≤
        d.adjointDefect j * Real.sqrt (weightedEnergy d.weightFn G H)
  adjoint_offset : ∀ j ∈ d.adjointSet, ∀ q ∈ d.params,
    |d.adjustedMultiplier q j - d.scale j * q j| ≤ d.adjointOffset j
  adjoint_inclusion : ∀ j ∈ d.adjointSet, ∀ q ∈ d.params,
    d.adjointQuad j * (2 * d.sizeBound) ^ 2 + 2 * d.sizeBound * Real.sqrt (d.adjointDefect j ^ 2
      + (vecNorm (d.actuatorAdjointError q j) / d.multiplierWeight) ^ 2) + d.adjointOffset j ≤
      |d.scale j| * d.radius j
  stiffNorm_nonneg : 0 ≤ d.stiffNorm
  stiff_norm : ∀ x : Fin k → ℝ, ∑ j ∈ d.adjointSetᶜ, (∑ i, d.frame i j * x i) ^ 2 ≤
    d.stiffNorm ^ 2 * ∑ i, x i ^ 2
  stiff_offset : ∀ q ∈ d.params, Real.sqrt (∑ j ∈ d.adjointSetᶜ,
    (∑ i, d.frame i j * d.multiplier q i - d.scale j * q j) ^ 2) ≤ d.stiffOffset
  stiff_inclusion : 2 * d.sizeBound * d.stiffNorm / d.multiplierWeight + d.stiffOffset ≤ d.stiffRadius
  nontrivial : ∀ q ∈ d.params, 4 * d.sizeBound ^ 2 / d.weight <
    (periodLIntegral (fun σ y => matSq (fderiv ℝ (d.profile q σ) y))).toReal

def ExtendedCertificateHypothesis : Prop :=
  ∃ (k : ℕ) (d : ExtendedCertificateData k), IsExtendedCertificate d

namespace ExtendedCertificateData

variable {k : ℕ} (d : ExtendedCertificateData k)

def withUnitWeight : ExtendedCertificateData k :=
  { d with
    actuator := fun i σ y => (1 / d.multiplierWeight) • d.actuator i σ y
    multiplier := fun q i => d.multiplierWeight * d.multiplier q i
    multiplierWeight := 1
    actuatorBound := d.actuatorBound / d.multiplierWeight
    frame := (1 / d.multiplierWeight) • d.frame
    stiffNorm := d.stiffNorm / d.multiplierWeight }

def atProfile : ExtendedCertificateData k :=
  { d with
    model := d.profile
    gapSize := 0
    formShift := 0
    coerciveL2 := d.coerciveL2 / (1 - d.transferLoss)
    coercivePin := d.coercivePin / (1 - d.transferLoss)
    rowWeight := fun a => d.rowWeight a / (1 - d.transferLoss) ^ 2
    rowBound := d.rowBound / (1 - d.transferLoss)
    modelFormBound := d.formBound
    defectRowBound := fun q => d.defectRowBound q / (1 - d.transferLoss) }

end ExtendedCertificateData

end Breakdown
end
end

/- Breakdown.Cert.ExtendedCoerciveDefs -/
section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

def secondDerivSq (H : Space →L[ℝ] Space →L[ℝ] Space) : ℝ :=
  ∑ j : Fin 3, ∑ l : Fin 3, ‖H (unitVector j) (unitVector l)‖ ^ 2

def baseDensity {C : Type} (convD convZ : C → Space → ℝ) (cl : C) (c : ℝ) (w : Space → ℝ) (y : Space)
    (x2 xc x1 xo x0 : ℝ) : ℝ :=
  (convD cl y - c) * x2 ^ 2 + (1 - convD cl y) * xc ^ 2 + (1 / 4 - convZ cl y) * xo ^ 2
    + (convZ cl y - ModeWeights.secondDerivNorm (convD cl) y - c * w y) * x1 ^ 2
    - ModeWeights.secondDerivNorm (convZ cl) y * x0 ^ 2

def velAmp (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  Real.sqrt (cnormSq (modeVel ι v σ y))

def gradAmp (G : ℝ → Space → (Space →L[ℝ] Space)) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  Real.sqrt (cnormSq (modeGrad ι G σ y))

def vortAmp (G : ℝ → Space → (Space →L[ℝ] Space)) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  Real.sqrt (cnormSq (curlOfGrad (modeGrad ι G σ y)))

def secondDerivAmp (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  Real.sqrt (cnormSq (modeSecondDeriv ι H σ y))

def vortGradAmp (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  Real.sqrt (cnormSq (curlGradOfSecondDeriv (modeSecondDeriv ι H σ y)))

def modeVals (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (ι : ℤ × ℤ) (σ : ℝ) (y : Space)
    (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : ℝ :=
  f (secondDerivAmp H ι σ y) (vortGradAmp H ι σ y) (gradAmp G ι σ y) (vortAmp G ι σ y) (velAmp v ι σ y)

def IsSplitLowerBound (X : ℝ) (Pos Rest : ℝ → Space → ℤ × ℤ → ℝ) (Blk J : ℝ → Space → ℝ) : Prop :=
  (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
      ((∑' ι : ℤ × ℤ, ENNReal.ofReal (-Rest σ y ι)) + ENNReal.ofReal (-Blk σ y))) < ⊤ ∧
    (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ((∑' ι : ℤ × ℤ, ENNReal.ofReal (Pos σ y ι))
        + (∑' ι : ℤ × ℤ, ENNReal.ofReal (Rest σ y ι)) + ENNReal.ofReal (Blk σ y) + ENNReal.ofReal (J σ y)))
        + ENNReal.ofReal (-X)
      ≤ ENNReal.ofReal X + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
        ((∑' ι : ℤ × ℤ, ENNReal.ofReal (-Rest σ y ι)) + ENNReal.ofReal (-Blk σ y) + ENNReal.ofReal (-J σ y))

open Classical in
def edgeSum (h : HarmonicBounds) (T : Set (ℤ × ℤ)) (X g : ℤ × ℤ → ℝ) (ι : ℤ × ℤ) : ℝ :=
  if ι ∈ T then ∑ β ∈ h.harmonics, (if ι - β ∈ T then 0 else X β * g (ι - β))
  else if -ι ∈ T then ∑ β ∈ h.harmonics, (if -ι - β ∈ T then 0 else X β * g (ι + β)) else 0

def pieceNorm (T : Set (ℤ × ℤ)) (g : ℤ × ℤ → ℝ) : ℝ :=
  Real.sqrt (∑' κ : ℤ × ℤ, ModeWeights.ind (PieceWeights.inPiece T κ) * g κ ^ 2)

def frameSpeedSup (W : ℝ → Space → Space) (a : ℝ) (y : Space) : ℝ :=
  ⨆ p : ℝ × ℝ, ‖W p.1 (axialRot p.2 y) + (1 / 2 : ℝ) • axialRot p.2 y
    - a • (-(axialRot p.2 y 1) • unitVector 0 + axialRot p.2 y 0 • unitVector 1)‖

def vortSup (W : ℝ → Space → Space) (y : Space) : ℝ :=
  ⨆ p : ℝ × ℝ, ‖curlVec (fderiv ℝ (W p.1) (axialRot p.2 y))‖

def vortGradSup (W : ℝ → Space → Space) (y : Space) : ℝ :=
  ⨆ p : ℝ × ℝ, ‖fderiv ℝ (fun x => curlVec (fderiv ℝ (W p.1) x)) (axialRot p.2 y)‖

open Classical in
def pieceEpsPos {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (β : Fin nE) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  ModeWeights.ind (PieceWeights.inPiece (m.epsP β).modes ι) * (m.epsP β).wt y
    * |PieceWeights.frameFreq P (m.epsP β).frame ι| * vortAmp G ι σ y ^ 2

def pieceEpsRestMode {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (h : HarmonicBounds)
    (W v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (β : Fin nE) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  -((m.epsP β).wt y * vortAmp G ι σ y
    * (edgeSum h (m.epsP β).modes (fun α => velAmp W α σ y) (fun κ => vortGradAmp H κ σ y) ι
      + edgeSum h (m.epsP β).modes (fun α => gradAmp (gradField W) α σ y) (fun κ => vortAmp G κ σ y) ι
      + edgeSum h (m.epsP β).modes (fun α => vortGradAmp (secondDerivField W) α σ y) (fun κ => velAmp v κ σ y) ι
      + edgeSum h (m.epsP β).modes (fun α => vortAmp (gradField W) α σ y) (fun κ => gradAmp G κ σ y) ι))

def pieceEpsBlock {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (W v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (β : Fin nE) (σ : ℝ) (y : Space) : ℝ :=
  -(((m.epsP β).wt y * frameSpeedSup W (m.epsP β).frame y + PieceWeights.wtGrad (m.epsP β).wt y)
      * pieceNorm (m.epsP β).modes (fun κ => vortGradAmp H κ σ y)
      * pieceNorm (m.epsP β).modes (fun κ => vortAmp G κ σ y))
    - (m.epsP β).wt y * ((1 / 2) * vortSup W y + |(m.epsP β).frame|)
      * pieceNorm (m.epsP β).modes (fun κ => vortAmp G κ σ y) ^ 2
    - (m.epsP β).wt y * vortGradSup W y * pieceNorm (m.epsP β).modes (fun κ => velAmp v κ σ y)
      * pieceNorm (m.epsP β).modes (fun κ => vortAmp G κ σ y)
    - (m.epsP β).wt y * vortSup W y * pieceNorm (m.epsP β).modes (fun κ => gradAmp G κ σ y)
      * pieceNorm (m.epsP β).modes (fun κ => vortAmp G κ σ y)

open Classical in
def pieceMuPos {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (v : ℝ → Space → Space)
    (β : Fin nM) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι) * (1 - m.cμ) * (m.muP β).wt y
    * |PieceWeights.frameFreq P (m.muP β).frame ι| * velAmp v ι σ y ^ 2

open Classical in
def pieceMuRestMode {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (h : HarmonicBounds)
    (W v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space)) (β : Fin nM) (ι : ℤ × ℤ) (σ : ℝ)
    (y : Space) : ℝ :=
  -((m.muP β).wt y * velAmp v ι σ y
      * edgeSum h (m.muP β).modes (fun α => velAmp W α σ y) (fun κ => gradAmp G κ σ y) ι)
    - ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
      * ((∑ α ∈ h.harmonics, gradAmp (gradField W) α σ y * velAmp v (ι - α) σ y) ^ 2 / (2 * (m.muP β).eta)
        + (1 / 2) * (m.muP β).eta * (m.muP β).wt y ^ 2 * velAmp v ι σ y ^ 2)

def pieceMuBlock {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (W v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (β : Fin nM) (σ : ℝ) (y : Space) : ℝ :=
  -(((m.muP β).wt y * frameSpeedSup W (m.muP β).frame y + PieceWeights.wtGrad (m.muP β).wt y)
      * pieceNorm (m.muP β).modes (fun κ => gradAmp G κ σ y)
      * pieceNorm (m.muP β).modes (fun κ => velAmp v κ σ y))
    - (m.muP β).wt y * |(m.muP β).frame| * pieceNorm (m.muP β).modes (fun κ => velAmp v κ σ y) ^ 2

def piecePos {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  ∑ β : Fin nE, pieceEpsPos m P G β ι σ y + ∑ β : Fin nM, pieceMuPos m P v β ι σ y

def pieceRest {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (h : HarmonicBounds) (w : Space → ℝ)
    (W v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  modeVals v G H ι σ y (baseDensity m.convD m.convZ (m.classOf ι) m.c w y)
    + ∑ β : Fin nE, pieceEpsRestMode m h W v G H β ι σ y + ∑ β : Fin nM, pieceMuRestMode m h W v G β ι σ y

def pieceBlock {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (W v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (σ : ℝ) (y : Space) : ℝ :=
  ∑ β : Fin nE, pieceEpsBlock m W v G H β σ y + ∑ β : Fin nM, pieceMuBlock m W v G β σ y

def transportPart (P : ℝ) (v : ℝ → Space → Space) (σ : ℝ) (y : Space) : Space :=
  (1 / P) • deriv (fun s => v s y) σ + (1 / 2 : ℝ) • v σ y + (1 / 2 : ℝ) • fderiv ℝ (v σ) y y

structure IsSmoothPerturbation (P : ℝ) (v : ℝ → Space → Space) : Prop where
  smooth : ContDiff ℝ ∞ (fun z : ℝ × Space => v z.1 z.2)
  periodic : IsTimePeriodic v
  divergence_free : ∀ σ y, divergenceAt (v σ) y = 0
  sixth_power : ∀ σ, ∫⁻ y, ENNReal.ofReal (‖v σ y‖ ^ 6) < ⊤
  weighted_finite : periodLIntegral (fun σ y => ‖v σ y‖ ^ 2 / (1 + ‖y‖) ^ 2) < ⊤
  derivatives_finite : ∀ j : ℕ, 1 ≤ j →
    periodLIntegral (fun σ y => ‖iteratedFDeriv ℝ j (v σ) y‖ ^ 2) < ⊤
  time_weighted_finite :
    periodLIntegral (fun σ y => ‖deriv (fun s => v s y) σ‖ ^ 2 / (1 + ‖y‖) ^ 2) < ⊤
  time_derivatives_finite : ∀ j : ℕ, 1 ≤ j →
    periodLIntegral (fun σ y => ‖iteratedFDeriv ℝ j (fun x => deriv (fun s => v s x) σ) y‖ ^ 2) < ⊤
  transport_finite : ∀ j : ℕ,
    periodLIntegral (fun σ y => ‖iteratedFDeriv ℝ j (transportPart P v σ) y‖ ^ 2) < ⊤

def IsSmoothApproximation (P : ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space)
    (u : ℕ → ℝ → Space → Space) : Prop :=
  (∀ n, IsSmoothPerturbation P (u n)) ∧
    Filter.Tendsto (fun n => periodLIntegral (fun σ y => matSq (gradField (u n) σ y - G σ y)))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n => periodLIntegral (fun σ y => secondDerivSq (secondDerivField (u n) σ y - H σ y)))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n => periodLIntegral (fun σ y => ‖u n σ y - v σ y‖ ^ 2 / (1 + ‖y‖) ^ 2))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n => periodLIntegral (fun σ y => ‖transportPart P (u n) σ y - g σ y‖ ^ 2))
      Filter.atTop (nhds 0)

def SmoothApproximationHolds : Prop :=
  ∀ (Γ : Set Symmetry) (P : ℝ) v G H g, IsPerturbation Γ P v G H g →
    ∃ u : ℕ → ℝ → Space → Space, IsSmoothApproximation P v G H g u

end Coercive

namespace CoerciveWeak

open PieceWeights

structure IsWeakSecondDerivState (W : ℝ → Space → Space)
    (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (D : ℝ) : Prop where
  smooth : ContDiff ℝ 1 (fun z : ℝ × Space => W z.1 z.2)
  periodic : IsTimePeriodic W
  divergence_free : ∀ σ y, divergenceAt (W σ) y = 0
  secondDeriv_measurable : AEStronglyMeasurable (fun z : ℝ × Space => HW z.1 z.2) volume
  secondDeriv_periodic : IsTimePeriodic HW
  secondDeriv_weak : ∀ σ, ∀ j : Fin 3,
    IsWeakGradient (fun y => fderiv ℝ (W σ) y (unitVector j)) (fun y => (HW σ y).flip (unitVector j))
  decay : ∀ σ y, ‖W σ y‖ ≤ D / (1 + ‖y‖) ∧ ‖fderiv ℝ (W σ) y‖ ≤ D / (1 + ‖y‖) ^ 2 ∧
    ‖HW σ y‖ ≤ D / (1 + ‖y‖) ^ 3

theorem isWeakSecondDerivState_of_profile {k : ℕ} (d : ExtendedCertificateData k)
    (hsmooth : ContDiff ℝ 1 (fun z : (Fin k → ℝ) × ℝ × Space => d.profile z.1 z.2.1 z.2.2))
    (hper : ∀ q, IsTimePeriodic (d.profile q))
    (hdiv : ∀ q ∈ d.params, ∀ σ y, divergenceAt (d.profile q σ) y = 0)
    (hdecay : ∀ q ∈ d.params, ∀ σ y, ‖d.profile q σ y‖ ≤ d.decay / (1 + ‖y‖) ∧
      ‖fderiv ℝ (d.profile q σ) y‖ ≤ d.decay / (1 + ‖y‖) ^ 2 ∧
      ‖d.profileSecondDeriv q σ y‖ ≤ d.decay / (1 + ‖y‖) ^ 3)
    (hmeas : ∀ q ∈ d.params,
      AEStronglyMeasurable (fun z : ℝ × Space => d.profileSecondDeriv q z.1 z.2) volume)
    (hhper : ∀ q ∈ d.params, IsTimePeriodic (d.profileSecondDeriv q))
    (hweak : ∀ q ∈ d.params, ∀ σ, ∀ j : Fin 3,
      IsWeakGradient (fun y => fderiv ℝ (d.profile q σ) y (unitVector j))
        (fun y => (d.profileSecondDeriv q σ y).flip (unitVector j)))
    (q : Fin k → ℝ) (hq : q ∈ d.params) :
    IsWeakSecondDerivState (d.profile q) (d.profileSecondDeriv q) d.decay :=
  { smooth := hsmooth.comp (contDiff_const.prodMk contDiff_id)
    periodic := hper q
    divergence_free := hdiv q hq
    secondDeriv_measurable := hmeas q hq
    secondDeriv_periodic := hhper q hq
    secondDeriv_weak := hweak q hq
    decay := hdecay q hq }

def vortGradMap (A : Space →L[ℝ] Space →L[ℝ] Space) : Space →L[ℝ] Space :=
  ∑ m : Fin 3, (innerSL ℝ (unitVector m)).smulRight (∑ j : Fin 3, vortGrad A j m • unitVector j)

def stretchFormWith (W : ℝ → Space → Space) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space)) (σ : ℝ) (y : Space) : ℝ :=
  -(∑ i : Fin 3, ∑ j : Fin 3, curlVec (G σ y) i
      * ((fderiv ℝ (W σ) y (unitVector j) i + fderiv ℝ (W σ) y (unitVector i) j) / 2) * curlVec (G σ y) j)
    + ∑ j : Fin 3, (∑ m : Fin 3, v σ y m * vortGrad (HW σ y) j m) * curlVec (G σ y) j
    + (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ m : Fin 3, ∑ l : Fin 3, ∑ j : Fin 3,
        alternatingSymbol i m l * vortGrad (HW σ y) j m * G σ y (unitVector j) i * v σ y l

theorem stretchFormWith_secondDerivField (W : ℝ → Space → Space) :
    stretchFormWith W (secondDerivField W) = stretchForm W := rfl

def densityPosWith {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds)
    (w : Space → ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (W : ℝ → Space → Space)
    (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (σ : ℝ) (y : Space) : ℝ≥0∞ :=
  (∑' ι : ℤ × ℤ, ENNReal.ofReal (m.modeTerm P h w v G H ι σ y))
    + ENNReal.ofReal (stretchFormWith W HW v G σ y)

def densityNegWith {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds)
    (w : Space → ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (W : ℝ → Space → Space)
    (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (σ : ℝ) (y : Space) : ℝ≥0∞ :=
  (∑' ι : ℤ × ℤ, ENNReal.ofReal (-m.modeTerm P h w v G H ι σ y))
    + ENNReal.ofReal (-stretchFormWith W HW v G σ y)

theorem densityPosWith_secondDerivField {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ)
    (h : HarmonicBounds) (w : Space → ℝ) (W : ℝ → Space → Space) :
    ∀ v G H σ y, densityPosWith m P h w v G H W (secondDerivField W) σ y = m.densityPos P h w v G H W σ y :=
  fun _ _ _ _ _ => rfl

theorem densityNegWith_secondDerivField {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ)
    (h : HarmonicBounds) (w : Space → ℝ) (W : ℝ → Space → Space) :
    ∀ v G H σ y, densityNegWith m P h w v G H W (secondDerivField W) σ y = m.densityNeg P h w v G H W σ y :=
  fun _ _ _ _ _ => rfl

structure IsAdmissibleWeak {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds)
    (w : Space → ℝ) (W : ℝ → Space → Space) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (w₀ epsSup epsGradSup ratio : ℝ) : Prop where
  finite_classes : Finite C
  c_pos : 0 < m.c
  c_lt_one : m.c < 1
  cμ_pos : 0 < m.cμ
  cμ_lt_one : m.cμ < 1
  period_pos : 0 < P
  weight_pos : 0 < w₀
  weight_lower : ∀ y, w₀ ≤ w y
  weight_measurable : Measurable w
  weight_axi : IsAxisymmetric w
  harmonics_neg : ∀ β ∈ h.harmonics, -β ∈ h.harmonics
  harmonics_zero : (0, 0) ∈ h.harmonics
  harmonics_span : ∀ σ y i, W σ y i = ∑ β ∈ h.harmonics, (modeVel β W σ y i).re
  ampW_ge : ∀ β ∈ h.harmonics, ∀ σ y, Real.sqrt (cnormSq (modeVel β W σ y)) ≤ h.ampW β y
  ampGradW_ge : ∀ β ∈ h.harmonics, ∀ σ y,
    Real.sqrt (cnormSq (modeGrad β (gradField W) σ y)) ≤ h.ampGradW β y
  ampVort_ge : ∀ β ∈ h.harmonics, ∀ σ y,
    Real.sqrt (cnormSq (curlOfGrad (modeGrad β (gradField W) σ y))) ≤ h.ampVort β y
  ampGradVort_ge : ∀ β ∈ h.harmonics, ∀ σ y,
    Real.sqrt (cnormSq (curlGradOfSecondDeriv (modeSecondDeriv β HW σ y))) ≤ h.ampGradVort β y
  supVort_ge : ∀ σ φ y, ‖curlVec (fderiv ℝ (W σ) (axialRot φ y))‖ ≤ h.supVort y
  supGradVort_ge : ∀ σ φ y,
    ‖vortGradMap (HW σ (axialRot φ y))‖ ≤ h.supGradVort y
  epsSpeed_ge : ∀ β σ φ y, ‖W σ (axialRot φ y) + (1 / 2 : ℝ) • axialRot φ y
    - (m.epsP β).frame • (-(axialRot φ y 1) • unitVector 0 + axialRot φ y 0 • unitVector 1)‖
      ≤ (m.epsP β).speed y
  muSpeed_ge : ∀ β σ φ y, ‖W σ (axialRot φ y) + (1 / 2 : ℝ) • axialRot φ y
    - (m.muP β).frame • (-(axialRot φ y 1) • unitVector 0 + axialRot φ y 0 • unitVector 1)‖
      ≤ (m.muP β).speed y
  eps_oneSided : ∀ β, ∃ Ωs > 0, ∀ ι ∈ (m.epsP β).modes, Ωs ≤ frameFreq P (m.epsP β).frame ι
  mu_oneSided : ∀ β, ∃ Ωs > 0, ∀ ι ∈ (m.muP β).modes, Ωs ≤ frameFreq P (m.muP β).frame ι
  mu_ratio : ∀ y ι, (∑ β : Fin nM, |sgn (m.muP β).modes ι| * (m.muP β).wt y) ^ 2
    ≤ ratio * ∑ β : Fin nM, |sgn (m.muP β).modes ι| * |frameFreq P (m.muP β).frame ι| * (m.muP β).wt y
  ratio_nonneg : 0 ≤ ratio
  eps_wt_nonneg : ∀ β y, 0 ≤ (m.epsP β).wt y
  mu_wt_nonneg : ∀ β y, 0 ≤ (m.muP β).wt y
  eps_increment : ∀ β, ∃ K, LipschitzWith K (m.epsP β).wt
  mu_increment : ∀ β, ∃ K, LipschitzWith K (m.muP β).wt
  eps_axi : ∀ β, IsAxisymmetric (m.epsP β).wt
  mu_axi : ∀ β, IsAxisymmetric (m.muP β).wt
  eps_sum_le : ∀ y, ∑ β : Fin nE, (m.epsP β).wt y ≤ epsSup
  eps_grad_sum_le : ∀ y, ∑ β : Fin nE, wtGrad (m.epsP β).wt y ≤ epsGradSup
  eps_decay : ∃ B, ∀ β y, ‖y‖ * (m.epsP β).wt y ≤ B
  mu_decay : ∃ B, ∀ β y, (m.muP β).wt y ≤ B ∧ ‖y‖ ^ 2 * (m.muP β).wt y ≤ B
    ∧ ‖y‖ * wtGrad (m.muP β).wt y ≤ B
  eps_free_pos : ∀ β y, 0 < (m.epsP β).share1 y ∧ 0 < (m.epsP β).share2 y ∧ 0 < (m.epsP β).len y
    ∧ 0 < (m.epsP β).t0 y ∧ 0 < (m.epsP β).t1 y ∧ 0 < (m.epsP β).t2 y ∧ 0 < (m.epsP β).t3 y
    ∧ 0 < (m.epsP β).scale y
  mu_free_pos : ∀ β y, 0 < (m.muP β).share y ∧ 0 < (m.muP β).t4 y
  mu_eta_pos : ∀ β, 0 < (m.muP β).eta
  eps_free_measurable : ∀ β, Measurable (m.epsP β).share1 ∧ Measurable (m.epsP β).share2
    ∧ Measurable (m.epsP β).len ∧ Measurable (m.epsP β).t0 ∧ Measurable (m.epsP β).t1
    ∧ Measurable (m.epsP β).t2 ∧ Measurable (m.epsP β).t3 ∧ Measurable (m.epsP β).scale
  mu_free_measurable : ∀ β, Measurable (m.muP β).share ∧ Measurable (m.muP β).t4
  eps_free_axi : ∀ β, IsAxisymmetric (m.epsP β).share1 ∧ IsAxisymmetric (m.epsP β).share2
    ∧ IsAxisymmetric (m.epsP β).len ∧ IsAxisymmetric (m.epsP β).t0 ∧ IsAxisymmetric (m.epsP β).t1
    ∧ IsAxisymmetric (m.epsP β).t2 ∧ IsAxisymmetric (m.epsP β).t3 ∧ IsAxisymmetric (m.epsP β).scale
  mu_free_axi : ∀ β, IsAxisymmetric (m.muP β).share ∧ IsAxisymmetric (m.muP β).t4
  convD_even : ∀ ι y, m.convD (m.classOf (-ι)) y = m.convD (m.classOf ι) y
  convZ_even : ∀ ι y, m.convZ (m.classOf (-ι)) y = m.convZ (m.classOf ι) y
  convD_smooth : ∀ c, ContDiff ℝ 2 (m.convD c)
  convZ_smooth : ∀ c, ContDiff ℝ 2 (m.convZ c)
  convD_nonneg : ∀ c y, 0 ≤ m.convD c y
  convD_axi : ∀ c, IsAxisymmetric (m.convD c)
  convZ_axi : ∀ c, IsAxisymmetric (m.convZ c)
  convD_decay : ∃ B, ∀ c y, ∀ j ≤ 2, ‖y‖ ^ j * ‖iteratedFDeriv ℝ j (m.convD c) y‖ ≤ B
  convZ_decay : ∃ B, ∀ c y, ∀ j ≤ 2, (1 + ‖y‖) ^ j * ‖iteratedFDeriv ℝ j (m.convZ c) y‖ ≤ B
  conv_le : ∀ ι y, m.convD (m.classOf ι) y ≤ 1 - m.shareHat h ι y


def PieceMultiplierDensityWeakHolds : Prop :=
  ∀ {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ)
    {k : ℕ} (Γ : Set Symmetry) (W : ℝ → Space → Space)
    (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (D : ℝ)
    (act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (hm : IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio)
    (hW : IsWeakSecondDerivState W HW D)
    (hwb : ∃ B, ∀ y, w y ≤ B)
    (hactm : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => act i z.1 z.2) volume)
    (hactp : ∀ i, IsTimePeriodic (act i))
    (hact2 : ∀ i, periodLIntegral (fun σ y => ‖act i σ y‖ ^ 2) < ⊤),
    ∀ v G H g, IsPerturbation Γ P v G H g →
    ∀ (κ : Fin k → ℝ) (F : ℝ → Space → Space),
      AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume → IsTimePeriodic F →
      periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ →
      IsRightSide W act κ v G g F →
      ∃ M, m.IsMultiplierField v G H M ∧
        m.seminormSq P v < ⊤ ∧
        periodNorm M ≤ Real.sqrt ((1 + epsSup + epsGradSup / Real.sqrt w₀) ^ 2 / m.c + ratio / m.cμ)
          * Real.sqrt (m.c * weightedEnergy w G H + m.cμ * (m.seminormSq P v).toReal) ∧
        (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, densityPosWith m P h w v G H W HW σ y)
            + ENNReal.ofReal (-m.multiplierGap P w act v G H κ F M)
          ≤ ENNReal.ofReal (m.multiplierGap P w act v G H κ F M)
            + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, densityNegWith m P h w v G H W HW σ y

def vortGradSupWith (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (y : Space) : ℝ :=
  ⨆ p : ℝ × ℝ, ‖vortGradMap (HW p.1 (axialRot p.2 y))‖

def pieceEpsRestModeWith {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (h : HarmonicBounds)
    (W : ℝ → Space → Space) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (β : Fin nE) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  -((m.epsP β).wt y * Coercive.vortAmp G ι σ y
    * (Coercive.edgeSum h (m.epsP β).modes (fun α => Coercive.velAmp W α σ y)
        (fun κ => Coercive.vortGradAmp H κ σ y) ι
      + Coercive.edgeSum h (m.epsP β).modes (fun α => Coercive.gradAmp (gradField W) α σ y)
        (fun κ => Coercive.vortAmp G κ σ y) ι
      + Coercive.edgeSum h (m.epsP β).modes (fun α => Coercive.vortGradAmp HW α σ y)
        (fun κ => Coercive.velAmp v κ σ y) ι
      + Coercive.edgeSum h (m.epsP β).modes (fun α => Coercive.vortAmp (gradField W) α σ y)
        (fun κ => Coercive.gradAmp G κ σ y) ι))

theorem pieceEpsRestModeWith_secondDerivField {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM)
    (h : HarmonicBounds) (W : ℝ → Space → Space) :
    pieceEpsRestModeWith m h W (secondDerivField W) = Coercive.pieceEpsRestMode m h W := rfl

def pieceEpsBlockWith {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (W : ℝ → Space → Space)
    (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (β : Fin nE) (σ : ℝ) (y : Space) : ℝ :=
  -(((m.epsP β).wt y * Coercive.frameSpeedSup W (m.epsP β).frame y + wtGrad (m.epsP β).wt y)
      * Coercive.pieceNorm (m.epsP β).modes (fun κ => Coercive.vortGradAmp H κ σ y)
      * Coercive.pieceNorm (m.epsP β).modes (fun κ => Coercive.vortAmp G κ σ y))
    - (m.epsP β).wt y * ((1 / 2) * Coercive.vortSup W y + |(m.epsP β).frame|)
      * Coercive.pieceNorm (m.epsP β).modes (fun κ => Coercive.vortAmp G κ σ y) ^ 2
    - (m.epsP β).wt y * vortGradSupWith HW y
      * Coercive.pieceNorm (m.epsP β).modes (fun κ => Coercive.velAmp v κ σ y)
      * Coercive.pieceNorm (m.epsP β).modes (fun κ => Coercive.vortAmp G κ σ y)
    - (m.epsP β).wt y * Coercive.vortSup W y
      * Coercive.pieceNorm (m.epsP β).modes (fun κ => Coercive.gradAmp G κ σ y)
      * Coercive.pieceNorm (m.epsP β).modes (fun κ => Coercive.vortAmp G κ σ y)

def pieceRestWith {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (h : HarmonicBounds)
    (w : Space → ℝ) (W : ℝ → Space → Space) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  Coercive.modeVals v G H ι σ y (Coercive.baseDensity m.convD m.convZ (m.classOf ι) m.c w y)
    + ∑ β : Fin nE, pieceEpsRestModeWith m h W HW v G H β ι σ y
    + ∑ β : Fin nM, Coercive.pieceMuRestMode m h W v G β ι σ y

def pieceBlockWith {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (W : ℝ → Space → Space)
    (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (σ : ℝ) (y : Space) : ℝ :=
  ∑ β : Fin nE, pieceEpsBlockWith m W HW v G H β σ y + ∑ β : Fin nM, Coercive.pieceMuBlock m W v G β σ y

theorem pieceRestWith_secondDerivField {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (h : HarmonicBounds)
    (w : Space → ℝ) (W : ℝ → Space → Space) :
    pieceRestWith m h w W (secondDerivField W) = Coercive.pieceRest m h w W := rfl

def PieceFieldExistsWeakHolds : Prop :=
  ∀ {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) (Γ : Set Symmetry) (W : ℝ → Space → Space) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (D : ℝ) {w₀ epsSup epsGradSup ratio : ℝ},
    IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio → (∃ B, ∀ y, w y ≤ B) →
    ∀ v G H g, IsPerturbation Γ P v G H g →
      m.seminormSq P v < ⊤ ∧ ∃ M, m.IsMultiplierField v G H M ∧
        periodNorm M ≤ Real.sqrt ((1 + epsSup + epsGradSup / Real.sqrt w₀) ^ 2 / m.c + ratio / m.cμ)
          * Real.sqrt (m.c * weightedEnergy w G H + m.cμ * (m.seminormSq P v).toReal)

def PieceDensityPassageWeakHolds : Prop :=
  ∀ {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) {k : ℕ} (Γ : Set Symmetry) (W : ℝ → Space → Space) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (D : ℝ) (act : Fin k → ℝ → Space → Space)
    {w₀ epsSup epsGradSup ratio : ℝ},
    IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio →
    IsWeakSecondDerivState W HW D →
    (∃ B, ∀ y, w y ≤ B) →
    (∀ i, AEStronglyMeasurable (fun z : ℝ × Space => act i z.1 z.2) volume) →
    (∀ i, IsTimePeriodic (act i)) →
    (∀ i, periodLIntegral (fun σ y => ‖act i σ y‖ ^ 2) < ⊤) →
    ∀ v G H g, IsPerturbation Γ P v G H g →
    ∀ u : ℕ → ℝ → Space → Space, Coercive.IsSmoothApproximation P v G H g u →
    ∀ (κ : Fin k → ℝ) (F : ℝ → Space → Space),
      AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume → IsTimePeriodic F →
      periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ →
      IsRightSide W act κ v G g F →
      ∀ M, m.IsMultiplierField v G H M →
      Coercive.IsSplitLowerBound (m.multiplierGap P w act v G H κ F M)
        (fun σ y ι => Coercive.piecePos m P v G ι σ y) (fun σ y ι => pieceRestWith m h w W HW v G H ι σ y)
        (fun σ y => pieceBlockWith m W HW v G H σ y) (stretchFormWith W HW v G)

def PieceAbsorbStepWeakHolds : Prop :=
  ∀ {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) (Γ : Set Symmetry) (W : ℝ → Space → Space) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (D : ℝ) {w₀ epsSup epsGradSup ratio : ℝ},
    IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio →
    IsWeakSecondDerivState W HW D →
    (∃ B, ∀ y, w y ≤ B) →
    ∀ v G H g, IsPerturbation Γ P v G H g → ∀ X : ℝ,
      Coercive.IsSplitLowerBound X (fun σ y ι => Coercive.piecePos m P v G ι σ y)
        (fun σ y ι => pieceRestWith m h w W HW v G H ι σ y)
        (fun σ y => pieceBlockWith m W HW v G H σ y) (stretchFormWith W HW v G) →
      (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, densityPosWith m P h w v G H W HW σ y) + ENNReal.ofReal (-X)
        ≤ ENNReal.ofReal X + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, densityNegWith m P h w v G H W HW σ y

theorem pieceMultiplierDensityWeak_of_nodes (hF : PieceFieldExistsWeakHolds)
    (hA : Coercive.SmoothApproximationHolds) (hP : PieceDensityPassageWeakHolds)
    (hY : PieceAbsorbStepWeakHolds) : PieceMultiplierDensityWeakHolds := by
  intro C nE nM m P h w k Γ W HW D act w₀ epsSup epsGradSup ratio hm hW hwb hactm hactp hact2
    v G H g hv κ F hFm hFp hF2 hR
  obtain ⟨hfin, M, hMF, hnorm⟩ := hF m P h w Γ W HW D hm hwb v G H g hv
  obtain ⟨u, hu⟩ := hA Γ P v G H g hv
  exact ⟨M, hMF, hfin, hnorm, hY m P h w Γ W HW D hm hW hwb v G H g hv _
    (hP m P h w Γ W HW D act hm hW hwb hactm hactp hact2 v G H g hv u hu κ F hFm hFp hF2 hR M hMF)⟩

section Extended

variable {k : ℕ}

def ExtendedCoerciveClause (d : ExtendedCertificateData k) : Prop :=
  ∀ q ∈ d.params, ∀ v G H g, IsPerturbation d.symmetries (d.period q) v G H g →
    ∀ (κ : Fin k → ℝ) (F : ℝ → Space → Space),
      AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume → IsTimePeriodic F →
      periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ →
      IsRightSide (d.model q) d.actuator κ v G g F →
      Real.sqrt (weightedEnergy d.weightFn G H + d.multiplierWeight ^ 2 * ∑ i, κ i ^ 2) ≤
        d.coerciveL2 * periodNorm F + d.rows F + d.coercivePin * vecNorm (fun i => pinValue (d.pin i) G)

theorem extendedCoerciveClause_of_isExtendedCertificate {d : ExtendedCertificateData k}
    (hd : IsExtendedCertificate d) : ExtendedCoerciveClause d :=
  hd.coercive

theorem rows_nonneg (d : ExtendedCertificateData k) (F : ℝ → Space → Space) : 0 ≤ d.rows F :=
  Real.sqrt_nonneg _

theorem zero_mem_params (d : ExtendedCertificateData k) (hr : ∀ j ∈ d.adjointSet, 0 ≤ d.radius j) :
    (0 : Fin k → ℝ) ∈ d.params := by
  simp only [ExtendedCertificateData.params, Set.mem_ofPred_eq]
  refine ⟨fun j hj => by simpa using hr j hj, ?_⟩
  have e : ∑ j ∈ d.adjointSetᶜ, (d.scale j * (0 : Fin k → ℝ) j) ^ 2 = 0 := by simp
  rw [e]
  positivity

theorem actuator_finite (d : ExtendedCertificateData k)
    (hnorm : ∑ i, periodLIntegral (fun σ y => ‖d.actuator i σ y‖ ^ 2) ≤
      ENNReal.ofReal (d.actuatorBound ^ 2)) (i : Fin k) :
    periodLIntegral (fun σ y => ‖d.actuator i σ y‖ ^ 2) < ⊤ :=
  lt_of_le_of_lt ((Finset.single_le_sum (fun j _ => zero_le) (Finset.mem_univ i)).trans hnorm)
    ENNReal.ofReal_lt_top

structure RowMultiplierInequality (d : ExtendedCertificateData k) (c cμ t a : ℝ) : Prop where
  c_pos : 0 < c
  cμ_nonneg : 0 ≤ cμ
  t_nonneg : 0 ≤ t
  a_nonneg : 0 ≤ a
  bound : ∀ q ∈ d.params, ∀ v G H g, IsPerturbation d.symmetries (d.period q) v G H g →
    ∀ (κ : Fin k → ℝ) (F : ℝ → Space → Space),
      AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume → IsTimePeriodic F →
      periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ →
      IsRightSide (d.model q) d.actuator κ v G g F →
      ∃ (M : ℝ → Space → Space) (n : ℝ),
        AEStronglyMeasurable (fun z : ℝ × Space => M z.1 z.2) volume ∧
        periodLIntegral (fun σ y => ‖M σ y‖ ^ 2) < ⊤ ∧ 0 ≤ n ∧
        periodNorm M ≤ a * Real.sqrt (c * weightedEnergy d.weightFn G H + cμ * n ^ 2) ∧
        c * (weightedEnergy d.weightFn G H + d.multiplierWeight ^ 2 * ∑ i, κ i ^ 2) + cμ * n ^ 2 ≤
          periodPairing F M + c * d.rows F ^ 2 + t * vecNorm (fun i => pinValue (d.pin i) G) ^ 2

theorem extendedCoerciveClause_of_rowMultiplierInequality {d : ExtendedCertificateData k}
    {c cμ t a : ℝ} (h : RowMultiplierInequality d c cμ t a) (hL2 : a / Real.sqrt c ≤ d.coerciveL2)
    (hPin : Real.sqrt (t / c) ≤ d.coercivePin) : ExtendedCoerciveClause d := by
  intro q hq v G H g hv κ F hFm hFp hF2 hR
  obtain ⟨M, n, hMm, hM2, hn, hMnorm, hineq⟩ := h.bound q hq v G H g hv κ F hFm hFp hF2 hR
  have hpair : periodPairing F M ≤ periodNorm F * periodNorm M :=
    (le_abs_self _).trans (periodPairing_abs_le hFm hMm hF2 hM2)
  have hineq' : c * (weightedEnergy d.weightFn G H + d.multiplierWeight ^ 2 * ∑ i, κ i ^ 2) + cμ * n ^ 2 ≤
      periodPairing F M + c * 1 ^ 2 * d.rows F ^ 2 + t * vecNorm (fun i => pinValue (d.pin i) G) ^ 2 := by
    rw [one_pow, mul_one]
    exact hineq
  have hbase := coercive_scalar_core h.c_pos h.cμ_nonneg h.t_nonneg h.a_nonneg zero_le_one
    (ENNReal.toReal_nonneg : 0 ≤ weightedEnergy d.weightFn G H)
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun i _ => sq_nonneg (κ i))))
    (Real.sqrt_nonneg _) (rows_nonneg d F) (Real.sqrt_nonneg _) hMnorm hpair hineq'
  refine hbase.trans ?_
  have hNF : 0 ≤ periodNorm F := Real.sqrt_nonneg _
  have hh0 : 0 ≤ vecNorm (fun i => pinValue (d.pin i) G) := Real.sqrt_nonneg _
  rw [one_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hL2 hNF) le_rfl)
    (mul_le_mul_of_nonneg_right hPin hh0)

def RowRestClause (d : ExtendedCertificateData k) {C : Type} {nE nM : ℕ}
    (m : (Fin k → ℝ) → PieceWeights C nE nM) (hs : (Fin k → ℝ) → HarmonicBounds)
    (HW : (Fin k → ℝ) → ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (c t : ℝ) : Prop :=
  ∀ q ∈ d.params, ∀ v G H g, IsPerturbation d.symmetries (d.period q) v G H g →
    ∀ (κ : Fin k → ℝ) (F : ℝ → Space → Space),
      AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume → IsTimePeriodic F →
      periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ →
      IsRightSide (d.model q) d.actuator κ v G g F →
      ∀ M, (m q).IsMultiplierField v G H M →
        (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
            densityNegWith (m q) (d.period q) (hs q) d.weightFn v G H (d.model q) (HW q) σ y) < ⊤ ∧
        ENNReal.ofReal (c * d.multiplierWeight ^ 2 * ∑ i, κ i ^ 2
            - ∑ i, κ i * periodPairing (d.actuator i) M
            - c * d.rows F ^ 2 - t * vecNorm (fun i => pinValue (d.pin i) G) ^ 2)
          + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
            densityNegWith (m q) (d.period q) (hs q) d.weightFn v G H (d.model q) (HW q) σ y
        ≤ (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
            densityPosWith (m q) (d.period q) (hs q) d.weightFn v G H (d.model q) (HW q) σ y)
          + ENNReal.ofReal (-(c * d.multiplierWeight ^ 2 * ∑ i, κ i ^ 2
            - ∑ i, κ i * periodPairing (d.actuator i) M
            - c * d.rows F ^ 2 - t * vecNorm (fun i => pinValue (d.pin i) G) ^ 2))

theorem rowMultiplierInequality_of_pieceDensity (hD : PieceMultiplierDensityWeakHolds)
    {d : ExtendedCertificateData k}
    (hrad : ∀ j ∈ d.adjointSet, 0 ≤ d.radius j)
    (hwup : ∀ y, d.weightFn y ≤ d.weightMax)
    (hactm : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => d.actuator i z.1 z.2) volume)
    (hactp : ∀ i, IsTimePeriodic (d.actuator i))
    (hact2 : ∀ i, periodLIntegral (fun σ y => ‖d.actuator i σ y‖ ^ 2) < ⊤)
    (HW : (Fin k → ℝ) → ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (D : (Fin k → ℝ) → ℝ)
    (hmodel : ∀ q ∈ d.params, IsWeakSecondDerivState (d.model q) (HW q) (D q))
    {C : Type} {nE nM : ℕ} (m : (Fin k → ℝ) → PieceWeights C nE nM)
    (hs : (Fin k → ℝ) → HarmonicBounds)
    {c cμ t epsSup epsGradSup ratio : ℝ}
    (hc : ∀ q ∈ d.params, (m q).c = c) (hcμ : ∀ q ∈ d.params, (m q).cμ = cμ) (ht : 0 ≤ t)
    (hm : ∀ q ∈ d.params, IsAdmissibleWeak (m q) (d.period q) (hs q) d.weightFn (d.model q) (HW q)
      d.weight epsSup epsGradSup ratio)
    (hrest : RowRestClause d m hs HW c t) :
    RowMultiplierInequality d c cμ t
      (Real.sqrt ((1 + epsSup + epsGradSup / Real.sqrt d.weight) ^ 2 / c + ratio / cμ)) := by
  have h0 := zero_mem_params d hrad
  have hc0 : 0 < c := hc 0 h0 ▸ (hm 0 h0).c_pos
  have hcμ0 : 0 < cμ := hcμ 0 h0 ▸ (hm 0 h0).cμ_pos
  refine ⟨hc0, hcμ0.le, ht, Real.sqrt_nonneg _, ?_⟩
  intro q hq v G H g hv κ F hFm hFp hF2 hR
  obtain ⟨M, hMF, hfin, hnorm, hdens⟩ := hD (m q) (d.period q) (hs q) d.weightFn d.symmetries
    (d.model q) (HW q) (D q) d.actuator (hm q hq) (hmodel q hq) ⟨d.weightMax, hwup⟩ hactm hactp hact2
    v G H g hv κ F hFm hFp hF2 hR
  obtain ⟨hneg, hbm⟩ := hrest q hq v G H g hv κ F hFm hFp hF2 hR M hMF
  set n2 := ((m q).seminormSq (d.period q) v).toReal with hn2
  have hn20 : 0 ≤ n2 := ENNReal.toReal_nonneg
  refine ⟨M, Real.sqrt n2, hMF.1, hMF.2.2.1, Real.sqrt_nonneg _, ?_, ?_⟩
  · rw [Real.sq_sqrt hn20]
    rw [← hc q hq, ← hcμ q hq]
    exact hnorm
  · rw [Real.sq_sqrt hn20]
    have key := ModeWeights.le_of_ennreal_bounds hneg hdens hbm
    unfold PieceWeights.multiplierGap at key
    rw [hc q hq, hcμ q hq] at key
    linarith

end Extended

end CoerciveWeak

end Breakdown
end
end

/- Breakdown.CertCell.StatementDefs -/
section

section

open scoped ContDiff ENNReal

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace SteadyCert

end SteadyCert

end Breakdown

end
end

section

section

open scoped ContDiff ENNReal

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

open SteadyCert

end CellCert

end Breakdown

end

end

section

open Matrix

noncomputable section

namespace Breakdown.CellCert.Finite

end Breakdown.CellCert.Finite

end

end

section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

namespace Assembly

open SteadyCert _root_.Breakdown.CellCert.Finite

end Assembly

end CellCert

end Breakdown

end

end

section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace Exterior

open SteadyCert Assembly

end Exterior

end CellCert

end Breakdown

end

end

section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly

namespace CellBox

variable (K : CellBox)

end CellBox

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

namespace CellBox

variable (K : CellBox)

end CellBox

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

namespace CellBases

variable (B : CellBases)

end CellBases

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

namespace CellScalars

variable {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars)

end CellScalars

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

end CellAnalysis

end CellCert

end Breakdown

end

end

section

open Matrix

noncomputable section

namespace Breakdown.CellCert.CellFormula

namespace ParamData

variable {D : Type} [Fintype D] [DecidableEq D] (P : ParamData D)

end ParamData

end Breakdown.CellCert.CellFormula

end

end

section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellFormula

open SteadyCert Assembly CellAnalysis

namespace FaceSegment

variable (S : FaceSegment)

end FaceSegment

namespace CellDatum

variable {modes : Finset ℤ} {Q q segs psegs corners : ℕ}

end CellDatum

namespace CellLayout

variable (L : CellLayout)

end CellLayout

namespace CellLayout

variable (L : CellLayout)

end CellLayout

namespace CellLayout

variable (L : CellLayout)

end CellLayout

namespace CellLayout

variable (L : CellLayout)

end CellLayout

end CellFormula

end CellCert

end Breakdown

end

end

section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellEnergy

open CellAnalysis CellFormula

section Rows

variable {D : Type} [Fintype D] [DecidableEq D]

end Rows

section Cell

variable {D : Type} [Fintype D] [DecidableEq D] {modes : Finset ℤ} {Q q : ℕ}
  (K : CellBox) (B : CellBases) (I : LowIndex D modes Q q)

end Cell

section Low

variable {D : Type} [Fintype D] [DecidableEq D] {modes : Finset ℤ} {Q q : ℕ} (I : LowIndex D modes Q q)

end Low

section Forms

open SteadyCert Assembly

end Forms

end CellEnergy

end CellCert

end Breakdown

end

end

section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellFormula

open SteadyCert Assembly CellAnalysis CellAnalysis.CellScalars

section Synthesis

variable {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (B : CellBases)

end Synthesis

section Pieces

end Pieces

section RowFunctional

variable {k N slots : ℕ} (c : FracCellData k N) (α : ℝ)

end RowFunctional

section Canonical

end Canonical

end CellFormula

end CellCert

end Breakdown

end

end

section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellCoordinates

open SteadyCert Assembly CellAnalysis CellFormula _root_.Breakdown.CellCert.Finite

end CellCoordinates

end CellCert

end Breakdown

end

end

section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly

end CellAnalysis

namespace CellCoordinates

open SteadyCert Assembly CellAnalysis CellFormula

end CellCoordinates

end CellCert

end Breakdown

end

end

section

open scoped ContDiff

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace GivenFields

open SteadyCert

end GivenFields

end CellCert

end Breakdown

end

end

section

open scoped ContDiff

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace GivenFields

open SteadyCert

end GivenFields

end CellCert

end Breakdown

end

end

section

open MeasureTheory

open scoped ContDiff

noncomputable section

namespace Breakdown

namespace CellCert

namespace Reduction

open SteadyCert

end Reduction

end CellCert

end Breakdown

end

end

section

open MeasureTheory

open scoped ContDiff

noncomputable section

namespace Breakdown

namespace CellCert

namespace Reduction

open SteadyCert

end Reduction

end CellCert

end Breakdown

end

end

section

open scoped ContDiff ENNReal

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace GivenFields

open SteadyCert

end GivenFields

end CellCert

end Breakdown

end

end

section

open MeasureTheory Polynomial

open scoped Interval

noncomputable section

namespace Breakdown

namespace CellCert

namespace Spectral

open SteadyCert

end Spectral

end CellCert

end Breakdown

end

end

section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace GivenModel

open SteadyCert CellAnalysis

end GivenModel

namespace GivenModel

open SteadyCert CellAnalysis

end GivenModel

namespace GivenModel

open SteadyCert CellAnalysis CellFormula

end GivenModel

end CellCert

end Breakdown

end

end

section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace Reduction

open SteadyCert Assembly CellAnalysis

end Reduction

end CellCert

end Breakdown

end

end

section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace Reduction

open SteadyCert Assembly CellAnalysis

end Reduction

end CellCert

end Breakdown

end

end

section

open scoped ContDiff ENNReal

open MeasureTheory Matrix Polynomial

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellSystem

open SteadyCert Assembly GivenFields Exterior CellAnalysis CellCoordinates CellFormula

open _root_.Breakdown.CellCert.Finite

section Choices

end Choices

end CellSystem

end CellCert

end Breakdown

end

end

end

section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

namespace CellBox

variable (K : CellBox)

end CellBox

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

namespace CellBox

variable (K : CellBox)

end CellBox

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

end CellAnalysis

namespace CellAnalysis

open SteadyCert Assembly

end CellAnalysis

end CellCert

end Breakdown

end
end

section

open MeasureTheory

noncomputable section

namespace Breakdown.CellCert.CellCoordinates

open SteadyCert Assembly CellAnalysis CellFormula

namespace MeshSkeletonInternal

end MeshSkeletonInternal

end Breakdown.CellCert.CellCoordinates

end
end

section

open Matrix

open scoped ComplexOrder

noncomputable section

namespace Breakdown

namespace CertCell

namespace Coupling

def quadForm {n : Type*} [Fintype n] (A : Matrix n n ℂ) (x : n → ℂ) : ℝ :=
  (star x ⬝ᵥ (A *ᵥ x)).re

def inverseWeightedSq {n : Type*} [Fintype n] [DecidableEq n] (D : Matrix n n ℂ) (a : n → ℂ) : ℝ :=
  quadForm D⁻¹ a

def realQuadForm {n : Type*} [Fintype n] (A : Matrix n n ℝ) (x : n → ℂ) : ℝ :=
  (star x ⬝ᵥ (A.map (fun t : ℝ => (t : ℂ)) *ᵥ x)).re

end Coupling

end CertCell

end Breakdown

end
end

section

open scoped ENNReal

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

open CellCert.CellAnalysis (CellBox IsCellBox cylPoint radialUnit angularUnit axialUnit)

def labelTime (ι : ℤ × ℤ) : ℤ := 2 * ι.2 - ι.1

def labelAzimuth (m : ℕ) (ι : ℤ × ℤ) : ℤ := ι.1 * m

def labelHarmonic (m : ℕ) (ι : ℤ × ℤ) : ℤ × ℤ := (labelTime ι, labelAzimuth m ι)

def labelFlip (ι : ℤ × ℤ) : ℤ × ℤ := (-ι.1, ι.2 - ι.1)

def flipLabel (ξ : ℤ × ℤ) : ℤ × ℤ := (ξ.1, -ξ.2)

def IsLatticeHarmonic (m : ℕ) (ξ : ℤ × ℤ) : Prop := ∃ ι, labelHarmonic m ι = ξ

def planePoint (p : ℝ × ℝ) : Space := cylPoint p.1 0 p.2

def labelVel (m : ℕ) (ι : ℤ × ℤ) (v : ℝ → Space → Space) (p : ℝ × ℝ) : Fin 3 → ℂ :=
  modeVel (labelHarmonic m ι) v 0 (planePoint p)

def labelGrad (m : ℕ) (ι : ℤ × ℤ) (G : ℝ → Space → (Space →L[ℝ] Space)) (p : ℝ × ℝ) :
    Fin 3 × Fin 3 → ℂ :=
  modeGrad (labelHarmonic m ι) G 0 (planePoint p)

def flipPoint (y : Space) : Space :=
  y 0 • unitVector 0 - y 1 • unitVector 1 - y 2 • unitVector 2

def frameSign (a : Fin 3) : ℝ := if a = 0 then 1 else -1

def frameUnit (θ : ℝ) : Fin 3 → Space := ![radialUnit θ, angularUnit θ, axialUnit]

def pointAngle (y : Space) : ℝ := Complex.arg ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I)

def pointPlane (y : Space) : ℝ × ℝ := (Real.sqrt (y 0 ^ 2 + y 1 ^ 2), y 2)

def labelPhase (m : ℕ) (ι : ℤ × ℤ) (σ θ : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * (labelTime ι : ℝ) * σ + (labelAzimuth m ι : ℝ) * θ : ℝ) : ℂ) * Complex.I)

structure CellPoly where
  deg : ℕ
  coef : Fin (deg + 1) → Fin (deg + 1) → ℂ

namespace CellPoly

def eval (K : CellBox) (P : CellPoly) (p : ℝ × ℝ) : ℂ :=
  ∑ i, ∑ j, P.coef i j * ((K.refR p.1 : ℂ) ^ (i : ℕ)) * ((K.refZ p.2 : ℂ) ^ (j : ℕ))

def zero : CellPoly := ⟨0, fun _ _ => 0⟩

end CellPoly

structure CellMesh where
  count : ℕ
  box : Fin count → CellBox
  resolved : Fin count → Finset (ℤ × ℤ)
  tested : Fin count → Finset (ℤ × ℤ)
  band : Fin count → Finset (ℤ × ℤ)
  skeletonDeg : Fin count → ℤ × ℤ → ℤ
  volumeDeg : Fin count → ℤ × ℤ → ℕ

namespace CellMesh

variable (M : CellMesh)

def closedHalfPlane : Set (ℝ × ℝ) := Set.Ici 0 ×ˢ Set.Ici 0

def region : Set (ℝ × ℝ) := ⋃ K, (M.box K).rect

def exterior : Set (ℝ × ℝ) := closedHalfPlane \ M.region

def maxVolumeDeg (K : Fin M.count) : ℕ := (M.resolved K).sup (M.volumeDeg K)

end CellMesh

structure IsCellMesh (M : CellMesh) : Prop where
  box_valid : ∀ K, IsCellBox (M.box K)
  boxes_apart : ∀ K L, K ≠ L → volume ((M.box K).rect ∩ (M.box L).rect) = 0
  tested_sub : ∀ K, M.tested K ⊆ M.resolved K
  band_apart : ∀ K, Disjoint (M.resolved K) (M.band K)
  resolved_neg : ∀ K ι, ι ∈ M.resolved K → -ι ∈ M.resolved K
  tested_neg : ∀ K ι, ι ∈ M.tested K → -ι ∈ M.tested K
  band_neg : ∀ K ι, ι ∈ M.band K → -ι ∈ M.band K
  axis_resolved : ∀ K, (M.box K).IsAxis → ∀ ι ∈ M.resolved K, ι.1 = 0
  skeletonDeg_ge : ∀ K, ∀ ι ∈ M.resolved K, -1 ≤ M.skeletonDeg K ι
  skeletonDeg_tested : ∀ K, ∀ ι ∈ M.tested K, 2 ≤ M.skeletonDeg K ι
  volumeDeg_ge : ∀ K, ∀ ι ∈ M.resolved K, max (M.skeletonDeg K ι) 0 + 2 ≤ (M.volumeDeg K ι : ℤ)
  skeletonDeg_neg : ∀ K ι, M.skeletonDeg K (-ι) = M.skeletonDeg K ι
  volumeDeg_neg : ∀ K ι, M.volumeDeg K (-ι) = M.volumeDeg K ι

structure CellVecField (count : ℕ) where
  labels : Fin count → Finset (ℤ × ℤ)
  comp : Fin count → ℤ × ℤ → Fin 3 → CellPoly

structure CellMatField (count : ℕ) where
  labels : Fin count → Finset (ℤ × ℤ)
  comp : Fin count → ℤ × ℤ → Fin 3 → Fin 3 → CellPoly

def labelValueAt {count : ℕ} (box : Fin count → CellBox) (comp : Fin count → ℤ × ℤ → CellPoly)
    (K : Fin count) (ι : ℤ × ℤ) (s : ℝ) (p : ℝ × ℝ) : ℂ :=
  if 0 ≤ p.2 then (comp K ι).eval (box K) p else (s : ℂ) * (comp K (labelFlip ι)).eval (box K) (p.1, -p.2)

namespace CellVecField

variable {count : ℕ} (F : CellVecField count)

def planeValue (box : Fin count → CellBox) (K : Fin count) (ι : ℤ × ℤ) (a : Fin 3) (p : ℝ × ℝ) : ℂ :=
  labelValueAt box (fun K ι => F.comp K ι a) K ι (frameSign a) p

def field (box : Fin count → CellBox) (m : ℕ) (σ : ℝ) (y : Space) : Space :=
  ∑ K, Set.indicator (box K).solid (fun y =>
    ∑ ι ∈ F.labels K, ∑ a : Fin 3,
      (labelPhase m ι σ (pointAngle y) * F.planeValue box K ι a (pointPlane y)).re
        • frameUnit (pointAngle y) a) y

def IsConjugateClosed (box : Fin count → CellBox) : Prop :=
  (∀ K ι, ι ∈ F.labels K → -ι ∈ F.labels K ∧ labelFlip ι ∈ F.labels K) ∧
    ∀ K ι a, ∀ p : ℝ × ℝ, (F.comp K (-ι) a).eval (box K) p = starRingEnd ℂ ((F.comp K ι a).eval (box K) p)

end CellVecField

namespace CellMatField

variable {count : ℕ} (F : CellMatField count)

def planeValue (box : Fin count → CellBox) (K : Fin count) (ι : ℤ × ℤ) (a b : Fin 3) (p : ℝ × ℝ) : ℂ :=
  labelValueAt box (fun K ι => F.comp K ι a b) K ι (frameSign a * frameSign b) p

def frameMap (θ : ℝ) (x : Fin 3 → Fin 3 → ℝ) : Space →L[ℝ] Space :=
  ∑ a : Fin 3, ∑ b : Fin 3, x a b • (innerSL ℝ (frameUnit θ b)).smulRight (frameUnit θ a)

def field (box : Fin count → CellBox) (m : ℕ) (σ : ℝ) (y : Space) : Space →L[ℝ] Space :=
  ∑ K, Set.indicator (box K).solid (fun y =>
    ∑ ι ∈ F.labels K, frameMap (pointAngle y) (fun a b =>
      (labelPhase m ι σ (pointAngle y) * F.planeValue box K ι a b (pointPlane y)).re)) y

def IsConjugateClosed (box : Fin count → CellBox) : Prop :=
  (∀ K ι, ι ∈ F.labels K → -ι ∈ F.labels K ∧ labelFlip ι ∈ F.labels K) ∧
    ∀ K ι a b, ∀ p : ℝ × ℝ,
      (F.comp K (-ι) a b).eval (box K) p = starRingEnd ℂ ((F.comp K ι a b).eval (box K) p)

end CellMatField

structure ModelPolys (count : ℕ) where
  velocity : CellVecField count
  vorticity : CellVecField count
  strain : CellMatField count
  vorticityGrad : CellMatField count
  periodInverse : ℝ

structure ModelErrors where
  velocity : ℝ
  vorticity : ℝ
  strain : ℝ
  vorticityGrad : ℝ
  velocityHigh : ℝ
  vorticityHigh : ℝ
  strainHigh : ℝ
  vorticityGradHigh : ℝ
  periodInverse : ℝ

structure ModeCharges where
  curl : ℤ × ℤ → ℝ × ℝ → ℝ
  product : ℤ × ℤ → ℝ × ℝ → ℝ
  gradient : ℤ × ℤ → ℝ × ℝ → ℝ
  length : ℤ × ℤ → ℝ × ℝ → ℝ

structure RowValues (count rowCount : ℕ) where
  cellOf : Fin rowCount → Fin count
  labelOf : Fin rowCount → ℤ × ℤ
  realPart : Fin rowCount → Bool
  testOf : Fin rowCount → ℕ
  testWeight : Fin count → ℤ × ℤ → ℝ
  testCount : Fin count → ℤ × ℤ → ℕ
  testField : Fin count → ℤ × ℤ → ℕ → Fin 3 → CellPoly

structure CellLayerData (k : ℕ) (C : Type) (nE nM : ℕ) where
  cert : ExtendedCertificateData k
  pieces : (Fin k → ℝ) → PieceWeights C nE nM
  bounds : (Fin k → ℝ) → HarmonicBounds
  given : ℝ → Space → Space
  givenHess : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)
  givenLabels : Finset (ℤ × ℤ)
  azimuthOrder : ℕ
  mesh : CellMesh
  rows : RowValues mesh.count cert.rowCount
  model : ModelPolys mesh.count
  modelErrors : Fin mesh.count → ModelErrors
  charges : Option (Fin mesh.count) → ModeCharges
  pinValues : Fin k → CellMatField mesh.count
  actuatorValues : Fin k → CellVecField mesh.count
  coercivity : ℝ
  formCoercivity : ℝ
  pinWeight : ℝ

namespace CellLayerData

variable {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)

def pinField (i : Fin k) : ℝ → Space → (Space →L[ℝ] Space) :=
  (D.pinValues i).field D.mesh.box D.azimuthOrder

end CellLayerData

def halfPlane : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.Ioi 0

namespace CellLayerData

variable {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)

def labelDensity (q : Fin k → ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (ι : ℤ × ℤ) (p : ℝ × ℝ) : ℝ :=
  (D.pieces q).modeTerm (D.cert.period q) (D.bounds q) D.cert.weightFn v G H (labelHarmonic D.azimuthOrder ι) 0
    (planePoint p)

def stretchPosMean (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space)) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (2 * Real.pi)) * ∫⁻ τ in Set.Icc (0 : ℝ) 1, ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
    ENNReal.ofReal (CoerciveWeak.stretchFormWith D.given D.givenHess v G τ (axialRot φ (planePoint p)))

def formPos (q : Fin k → ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) : ℝ≥0∞ :=
  (∑' ι : ℤ × ℤ, ∫⁻ p in halfPlane, ENNReal.ofReal (D.labelDensity q v G H ι p * p.1))
    + ∫⁻ p in halfPlane, D.stretchPosMean v G p * ENNReal.ofReal p.1

end CellLayerData

structure ModeCoefficients where
  hess : ℝ
  curlHess : ℝ
  curl : ℝ
  strain : ℝ
  velocity : ℝ

namespace ModeCoefficients

def ofPieces {C : Type} {nE nM : ℕ} (w : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (wt : Space → ℝ)
    (m : ℕ) (ι : ℤ × ℤ) (p : ℝ × ℝ) : ModeCoefficients where
  hess := w.convD (w.classOf (labelHarmonic m ι)) (planePoint p) - w.c
  curlHess := 1 - w.shareHat h (labelHarmonic m ι) (planePoint p) - w.convD (w.classOf (labelHarmonic m ι)) (planePoint p)
  curl := w.coefA P h (labelHarmonic m ι) (planePoint p) - w.convZ (w.classOf (labelHarmonic m ι)) (planePoint p)
  strain := w.coefAA h wt (labelHarmonic m ι) (planePoint p)
  velocity := w.coefB P h (labelHarmonic m ι) (planePoint p)

end ModeCoefficients

end CertCell

end Breakdown

end
end

section

open scoped ContDiff ENNReal ComplexOrder

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CertCell

namespace Bridge

structure IsModeClass (Γ : Set Symmetry) (m : ℕ) : Prop where
  order_pos : 1 ≤ m
  twisted : ∃ γ ∈ Γ, (∀ y, γ.1 y = axialRot (Real.pi / m) y) ∧ γ.2 = 1 / 2
  flip : ∃ γ ∈ Γ, (∀ y, γ.1 y = flipPoint y) ∧ γ.2 = 0

structure HasMeasurableBoundData {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (h : HarmonicBounds) : Prop where
  eps_speed_measurable : ∀ β, Measurable (m.epsP β).speed
  mu_speed_measurable : ∀ β, Measurable (m.muP β).speed
  amplitudes_measurable : ∀ β, Measurable (h.ampW β) ∧ Measurable (h.ampGradW β) ∧ Measurable (h.ampVort β)
    ∧ Measurable (h.ampGradVort β)
  sups_measurable : Measurable h.supVort ∧ Measurable h.supGradVort

structure IsHarmonicExpansion (S : Finset (ℤ × ℤ)) (W : ℝ → Space → Space)
    (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) : Prop where
  symmetric : ∀ β ∈ S, -β ∈ S
  field_span : ∀ σ y i, W σ y i = ∑ β ∈ S, (modeVel β W σ y i).re
  gradient_span : ∀ σ y i j, fderiv ℝ (W σ) y (unitVector j) i = ∑ β ∈ S, (modeGrad β (gradField W) σ y (i, j)).re
  hessian_span : ∀ σ y i j l, HW σ y (unitVector j) (unitVector l) i = ∑ β ∈ S, (modeSecondDeriv β HW σ y (i, j, l)).re

def azimuthPhase (m : ℕ) (n : ℤ) (θ : ℝ) : ℂ := Complex.exp (((n * m * θ : ℝ) : ℂ) * Complex.I)

def patch (ρ₁ ρ₂ h : ℝ) : Set (ℝ × ℝ) := Set.Icc ρ₁ ρ₂ ×ˢ Set.Icc 0 h

def patchGradSq (k : ℤ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  ‖fderiv ℝ φ p (1, 0)‖ ^ 2 + ‖fderiv ℝ φ p (0, 1)‖ ^ 2 + (k : ℝ) ^ 2 * ‖φ p‖ ^ 2 / p.1 ^ 2

structure PlaneSegment where
  lower : ℝ
  upper : ℝ
  height : ℝ
  testCount : ℕ
  test : Fin testCount → ℝ → ℝ

structure IsPlaneSegment (S : PlaneSegment) : Prop where
  lower_pos : 0 < S.lower
  lower_lt_upper : S.lower < S.upper
  height_pos : 0 < S.height
  test_continuous : ∀ j, Continuous (S.test j)

structure CrossWaveEntry where
  azimuthOrder : ℕ
  waveModes : Finset ℤ
  strainMode : ℤ → ℝ × ℝ → Fin 3 × Fin 3 → ℂ
  vorticityGradMode : ℤ → ℝ × ℝ → Fin 3 × Fin 3 × Fin 3 → ℂ
  region : Set (ℝ × ℝ)
  strainBound : ℝ
  vorticityGradBound : ℝ
  balance : ℝ
  length : ℝ

structure IsCrossWaveEntry (X : CrossWaveEntry) : Prop where
  order_pos : 1 ≤ X.azimuthOrder
  strainBound_nonneg : 0 ≤ X.strainBound
  vorticityGradBound_nonneg : 0 ≤ X.vorticityGradBound
  balance_pos : 0 < X.balance
  length_pos : 0 < X.length
  strain_majorant : ∀ p ∈ X.region, ∀ θ (u : Fin 3 → ℂ), cnormSq (fun i => ∑ j : Fin 3,
      (∑ n ∈ X.waveModes, azimuthPhase X.azimuthOrder n θ
        * ((X.strainMode n p (i, j) + X.strainMode n p (j, i)) / 2)) * u j) ≤ X.strainBound ^ 2 * cnormSq u
  vorticityGrad_majorant : ∀ p ∈ X.region, ∀ θ (u : Fin 3 → ℂ), cnormSq (fun j => ∑ l : Fin 3,
      (∑ n ∈ X.waveModes, azimuthPhase X.azimuthOrder n θ
        * curlGradOfSecondDeriv (X.vorticityGradMode n p) (j, l)) * u l) ≤ X.vorticityGradBound ^ 2 * cnormSq u

end Bridge

end CertCell

end Breakdown

end
end

section

open Matrix Breakdown.CellCert.Finite

noncomputable section

namespace Breakdown.CertCell.Certificate

structure SignedTree (A B : Type) where
  Leaf : Type
  leafFintype : Fintype Leaf
  Node : Type
  nodeFintype : Fintype Node
  Column : Type
  columnFintype : Fintype Column
  leafForm : Leaf → Matrix (A ⊕ B) (A ⊕ B) ℝ
  leafNode : Leaf → Node
  parent : Node → Option Node
  root : Node
  front : Node → Matrix (A ⊕ B) (A ⊕ B) ℝ
  pivots : Node → Finset (A ⊕ B)
  slack : Node → A ⊕ B → ℝ
  columnNode : Column → Node
  column : Column → A ⊕ B → ℝ

namespace SignedTree

variable {A B : Type} [Fintype A] [Fintype B] (T : SignedTree A B)

open Classical in
def nodeInput (ν : T.Node) : Matrix (A ⊕ B) (A ⊕ B) ℝ :=
  haveI := T.leafFintype; haveI := T.nodeFintype
  (∑ l ∈ Finset.univ.filter (fun l => T.leafNode l = ν), T.leafForm l)
    + ∑ μ ∈ Finset.univ.filter (fun μ => T.parent μ = some ν), T.front μ

end SignedTree

structure PassesPivotCount {A B : Type} [Fintype A] [Fintype B] (T : SignedTree A B) : Prop where
  every_variable_pivoted : ∀ j, ∃ ν, j ∈ T.pivots ν
  slack_positive : ∀ ν, ∀ j ∈ T.pivots ν, 0 < T.slack ν j
  root_front_nonneg : ∀ x, 0 ≤ quadValue (T.front T.root) x
  column_count : (haveI := T.columnFintype; Fintype.card T.Column) ≤ Fintype.card B

def pivotDiagonal {n : Type*} [DecidableEq n] (pivot : Finset n) (δ : n → ℝ) : Matrix n n ℝ :=
  diagonal (fun j => if j ∈ pivot then δ j else 0)

def slackRemainder {n p q : Type*} [Fintype n] [DecidableEq n] [Fintype p] [Fintype q]
    (M S : Matrix n n ℝ) (pivot : Finset n) (δ : n → ℝ) (Fp : Matrix n p ℝ) (Fm : Matrix n q ℝ) :
    Matrix n n ℝ :=
  M - pivotDiagonal pivot δ - Fp * Fpᵀ + Fm * Fmᵀ - S

def complexDiagonal {n : Type*} [DecidableEq n] (pivot : Finset n) (δ : n → ℝ) : Matrix n n ℂ :=
  (pivotDiagonal pivot δ).map (fun t : ℝ => (t : ℂ))

def complexSlackRemainder {n p q : Type*} [Fintype n] [DecidableEq n] [Fintype p] [Fintype q]
    (M S : Matrix n n ℂ) (pivot : Finset n) (δ : n → ℝ) (Fp : Matrix n p ℂ) (Fm : Matrix n q ℂ) :
    Matrix n n ℂ :=
  M - complexDiagonal pivot δ - Fp * Fpᴴ + Fm * Fmᴴ - S

def ofRealVec {m : Type*} (y : m → ℝ) : m → ℂ := fun k => (y k : ℂ)

def realRestriction {n m : Type*} [Fintype n] (E : Matrix n m ℂ) (M : Matrix n n ℂ) : Matrix m m ℝ :=
  (Eᴴ * M * E).map Complex.re

def realColumns {n m q : Type*} [Fintype n] (E : Matrix n m ℂ) (t : ℝ) (F : Matrix n q ℂ) :
    q ⊕ q → m → ℝ
  | Sum.inl c => fun k => Real.sqrt t * ((Eᴴ *ᵥ fun i => F i c) k).re
  | Sum.inr c => fun k => Real.sqrt t * ((Eᴴ *ᵥ fun i => F i c) k).im

structure CoordinateRealification (n m : Type) where
  realIndex : n → Option m
  imagIndex : n → Option m
  imagSign : n → ℝ

structure IsCoordinateOn {n m : Type} (R : CoordinateRealification n m) (pivot : Finset n) :
    Prop where
  sign_sq : ∀ j ∈ pivot, R.imagSign j ^ 2 = 1
  real_ne_imag : ∀ j ∈ pivot, ∀ k, R.realIndex j = some k → R.imagIndex j ≠ some k

namespace CoordinateRealification

variable {n m : Type} (R : CoordinateRealification n m)

def matrix [DecidableEq m] : Matrix n m ℂ := fun j k =>
  (if R.realIndex j = some k then 1 else 0)
    + (R.imagSign j : ℂ) * Complex.I * (if R.imagIndex j = some k then 1 else 0)

def Owns (j : n) (k : m) : Prop := R.realIndex j = some k ∨ R.imagIndex j = some k

open Classical in
def pivotImage [Fintype m] (pivot : Finset n) : Finset m :=
  Finset.univ.filter (fun k => ∃ j ∈ pivot, R.Owns j k)

open Classical in
def slackOn (pivot : Finset n) (s : n → ℝ) (k : m) : ℝ :=
  ∑ j ∈ pivot, if R.Owns j k then s j else 0

end CoordinateRealification

namespace SignedTree

variable {A B : Type} [Fintype A] [Fintype B] (T : SignedTree A B)

open Classical in
def nodeColumns (ν : T.Node) : Matrix (A ⊕ B) T.Column ℝ := fun i c =>
  if T.columnNode c = ν then T.column c i else 0

end SignedTree

structure RealNodeData (A B : Type) where
  Pos : Type
  posFintype : Fintype Pos
  input : Matrix (A ⊕ B) (A ⊕ B) ℝ
  base : Matrix (A ⊕ B) (A ⊕ B) ℝ
  pivotValue : A ⊕ B → ℝ
  weight : A ⊕ B → ℝ
  radius : A ⊕ B → ℝ
  posColumns : Matrix (A ⊕ B) Pos ℝ

structure ComplexNodeData (A B : Type) where
  Index : Type
  indexFintype : Fintype Index
  Pos : Type
  posFintype : Fintype Pos
  Neg : Type
  negFintype : Fintype Neg
  coords : CoordinateRealification Index (A ⊕ B)
  factor : ℝ
  input : Matrix Index Index ℂ
  base : Matrix Index Index ℂ
  pivot : Finset Index
  pivotValue : Index → ℝ
  weight : Index → ℝ
  radius : Index → ℝ
  posColumns : Matrix Index Pos ℂ
  negColumns : Matrix Index Neg ℂ

end Breakdown.CertCell.Certificate

end
end

section

open Matrix Breakdown.CellCert.Finite

noncomputable section

namespace Breakdown.CertCell.Certificate

open Classical in
structure PassesRealNodeEnclosure {A B : Type} [Fintype A] [Fintype B] (T : SignedTree A B)
    (ν : T.Node) (D : RealNodeData A B) (E F : Matrix (A ⊕ B) (A ⊕ B) ℝ) : Prop where
  input_lower : ∀ x, quadValue D.input x ≤ quadValue (T.nodeInput ν) x + quadValue E (fun i => |x i|)
  input_symm : D.inputᵀ = D.input
  base_symm : D.baseᵀ = D.base
  weight_pos : ∀ j, 0 < D.weight j
  input_error_nonneg : ∀ i j, 0 ≤ E i j
  input_error_symm : Eᵀ = E
  front_error_nonneg : ∀ i j, 0 ≤ F i j
  front_error_symm : Fᵀ = F
  row_bound : ∀ i, D.weight i * ∑ j, (|(haveI := D.posFintype; haveI := T.columnFintype;
    slackRemainder D.input D.base (T.pivots ν) D.pivotValue D.posColumns (T.nodeColumns ν)) i j|
      + E i j + F i j) / D.weight j ≤ D.radius i
  front_upper : ∀ x, quadValue (T.front ν) x
    ≤ quadValue (D.base - pivotDiagonal (Finset.univ \ T.pivots ν) D.radius) x
      + quadValue F (fun i => |x i|)
  slack_le : ∀ j ∈ T.pivots ν, T.slack ν j ≤ D.pivotValue j - D.radius j

open Classical in
structure PassesComplexNodeEnclosure {A B : Type} [Fintype A] [Fintype B] (T : SignedTree A B)
    (ν : T.Node) (D : ComplexNodeData A B) (E F : Matrix D.Index D.Index ℝ) : Prop where
  coordinates : IsCoordinateOn D.coords D.pivot
  factor_nonneg : 0 ≤ D.factor
  input_self_adjoint : D.inputᴴ = D.input
  base_self_adjoint : D.baseᴴ = D.base
  weight_pos : ∀ j, 0 < D.weight j
  input_error_nonneg : ∀ i j, 0 ≤ E i j
  input_error_symm : Eᵀ = E
  front_error_nonneg : ∀ i j, 0 ≤ F i j
  front_error_symm : Fᵀ = F
  row_bound : ∀ i, D.weight i * (haveI := D.indexFintype; ∑ j,
    (‖(haveI := D.posFintype; haveI := D.negFintype;
      complexSlackRemainder D.input D.base D.pivot D.pivotValue D.posColumns D.negColumns) i j‖
      + E i j + F i j) / D.weight j) ≤ D.radius i
  input_lower : ∀ x, quadValue (haveI := D.indexFintype;
      D.factor • realRestriction D.coords.matrix D.input) x
    ≤ quadValue (T.nodeInput ν) x + D.factor * (haveI := D.indexFintype;
      quadValue E (fun i => ‖(D.coords.matrix *ᵥ ofRealVec x) i‖))
  front_upper : ∀ x, quadValue (T.front ν) x
    ≤ quadValue (haveI := D.indexFintype; D.factor • realRestriction D.coords.matrix
        (D.base - complexDiagonal (Finset.univ \ D.pivot) D.radius)) x
      + D.factor * (haveI := D.indexFintype;
        quadValue F (fun i => ‖(D.coords.matrix *ᵥ ofRealVec x) i‖))
  pivots_eq : T.pivots ν = D.coords.pivotImage D.pivot
  slack_le : ∀ k ∈ T.pivots ν,
    T.slack ν k ≤ D.factor * D.coords.slackOn D.pivot (fun j => D.pivotValue j - D.radius j) k
  columns : ∃ e : D.Neg ⊕ D.Neg → T.Column, Function.Injective e ∧ ∀ c,
    T.columnNode (e c) = ν ∧
      T.column (e c) = (haveI := D.indexFintype; realColumns D.coords.matrix D.factor D.negColumns c)

def PassesNodeEnclosure {A B : Type} [Fintype A] [Fintype B] (T : SignedTree A B) (ν : T.Node) :
    Prop :=
  (∃ (D : RealNodeData A B) (E F : Matrix (A ⊕ B) (A ⊕ B) ℝ), PassesRealNodeEnclosure T ν D E F) ∨
    ∃ (D : ComplexNodeData A B) (E F : Matrix D.Index D.Index ℝ), PassesComplexNodeEnclosure T ν D E F

end Breakdown.CertCell.Certificate

end
end

section

open scoped ENNReal ComplexOrder

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

open CellCert.CellAnalysis (CellBox IsCellBox)

open CellCert.GivenFields (ChartParams IsChartParams chartT heightRatio Spline TensorMesh IsTensorMesh
  cellCount atFirst atSecond tDeriv xDeriv)

def CellPoly.scale (c : ℂ) (P : CellPoly) : CellPoly := ⟨P.deg, fun i j => c * P.coef i j⟩

def rowPartFactor (realPart : Bool) : ℂ := if realPart then 1 else -Complex.I

namespace RowValues

variable {count rowCount : ℕ} (R : RowValues count rowCount)

open Classical in
def generator (a : Fin rowCount) : CellVecField count where
  labels K := if K = R.cellOf a then {R.labelOf a, labelFlip (R.labelOf a)} else ∅
  comp K ι c := if K = R.cellOf a ∧ ι = R.labelOf a then
      (R.testField K ι (R.testOf a) c).scale (rowPartFactor (R.realPart a)) else CellPoly.zero

def generatorField (box : Fin count → CellBox) (m : ℕ) (a : Fin rowCount) : ℝ → Space → Space :=
  (R.generator a).field box m

def testValue (box : Fin count → CellBox) (a : Fin rowCount) (c : Fin 3) (p : ℝ × ℝ) : ℂ :=
  (R.testField (R.cellOf a) (R.labelOf a) (R.testOf a) c).eval (box (R.cellOf a)) p

def fieldPairingMatrix (box : Fin count → CellBox) (m : ℕ) : Matrix (Fin rowCount) (Fin rowCount) ℝ :=
  fun a b => periodPairing (R.generatorField box m a) (R.generatorField box m b)

open Classical in
def mix (box : Fin count → CellBox) (m : ℕ) : Matrix (Fin rowCount) (Fin rowCount) ℝ :=
  if h : (R.fieldPairingMatrix box m).IsHermitian then h.cfc (fun x => (Real.sqrt x)⁻¹) else 0

def rowFieldOf (box : Fin count → CellBox) (m : ℕ) (a : Fin rowCount) : ℝ → Space → Space :=
  fun σ y => ∑ b, R.mix box m a b • R.generatorField box m b σ y

def rowWeightOf (c : ℝ) (a : Fin rowCount) : ℝ := R.testWeight (R.cellOf a) (R.labelOf a) / c

def testBlockMatrix (box : Fin count → CellBox) (K : Fin count) (ι : ℤ × ℤ) :
    Matrix (Fin (R.testCount K ι)) (Fin (R.testCount K ι)) ℂ := fun i j =>
  ∫ p in (box K).rect, (p.1 : ℂ) * ∑ c : Fin 3,
    (R.testField K ι j c).eval (box K) p * starRingEnd ℂ ((R.testField K ι i c).eval (box K) p)

end RowValues

namespace Instance

structure IsRowValues {rowCount : ℕ} (M : CellMesh) (R : RowValues M.count rowCount) (m : ℕ) (tauMax : ℝ) : Prop where
  mesh_valid : IsCellMesh M
  azimuth_pos : 0 < m
  row_tested : ∀ a, R.labelOf a ∈ M.tested (R.cellOf a)
  test_index : ∀ a, R.testOf a < R.testCount (R.cellOf a) (R.labelOf a)
  rows_distinct : ∀ a b, R.cellOf a = R.cellOf b → R.labelOf a = R.labelOf b → R.testOf a = R.testOf b →
    R.realPart a = R.realPart b → a = b
  weight_pos : ∀ K, ∀ ι ∈ M.tested K, 0 < R.testWeight K ι
  weight_le : ∀ K, ∀ ι ∈ M.tested K, R.testWeight K ι ≤ tauMax
  weight_neg : ∀ K, ∀ ι ∈ M.tested K, R.testWeight K (-ι) = R.testWeight K ι
  tests_conj : ∀ K, ∀ ι ∈ M.tested K, R.testCount K (-ι) = R.testCount K ι ∧
    ∀ i < R.testCount K ι, ∀ c (p : ℝ × ℝ),
      (R.testField K (-ι) i c).eval (M.box K) p = starRingEnd ℂ ((R.testField K ι i c).eval (M.box K) p)
  rows_one_member : ∀ a b, R.cellOf a = R.cellOf b → R.labelOf a = -R.labelOf b → R.labelOf a = R.labelOf b
  zero_label_real : ∀ a, R.labelOf a = -R.labelOf a → R.realPart a = true
  rows_complete : ∀ K, ∀ ι ∈ M.tested K, ∀ i < R.testCount K ι, ∀ part : Bool, (ι = -ι → part = true) →
    ∃ a, R.cellOf a = K ∧ (R.labelOf a = ι ∨ R.labelOf a = -ι) ∧ R.testOf a = i ∧ R.realPart a = part
  test_solenoidal : ∀ a (p : ℝ × ℝ),
    (p.1 : ℂ) * deriv (fun r => R.testValue M.box a 0 (r, p.2)) p.1
      + R.testValue M.box a 0 p
      + Complex.I * (labelAzimuth m (R.labelOf a) : ℂ) * R.testValue M.box a 1 p
      + (p.1 : ℂ) * deriv (fun z => R.testValue M.box a 2 (p.1, z)) p.2 = 0
  test_axis : ∀ a (p : ℝ × ℝ), (M.box (R.cellOf a)).IsAxis → p.1 = 0 →
    R.testValue M.box a 0 p = 0 ∧ R.testValue M.box a 1 p = 0
  block_posDef : ∀ K, ∀ ι ∈ M.tested K, (R.testBlockMatrix M.box K ι).PosDef

structure IsRowInstance {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (tauMax : ℝ) : Prop where
  values : IsRowValues D.mesh D.rows D.azimuthOrder tauMax
  rowField_eq : D.cert.rowField = D.rows.rowFieldOf D.mesh.box D.azimuthOrder
  rowWeight_eq : D.cert.rowWeight = D.rows.rowWeightOf D.coercivity
  coercivity_pos : 0 < D.coercivity
  rowBound_nonneg : 0 ≤ D.cert.rowBound
  rowBound_ge : tauMax / D.coercivity ≤ D.cert.rowBound ^ 2

structure ChartScalar where
  upper : Spline
  lower : Spline
  decay : ℕ

namespace ChartScalar

def eval (P : ChartParams) (S : ChartScalar) (y : Space) : ℝ :=
  (1 - chartT P y) ^ S.decay *
    (if 0 ≤ y 2 then (S.upper.evalHalf (chartT P y) (heightRatio y)).re
      else (S.lower.evalHalf (chartT P y) (-heightRatio y)).re)

def mirror (S : ChartScalar) : ChartScalar := ⟨S.lower, S.upper, S.decay⟩

end ChartScalar

structure SplineJoins (a : ℕ) (S : Spline) : Prop where
  mesh : IsTensorMesh S.mesh
  t_joins : ∀ i, 1 ≤ i → i < cellCount S.mesh.tBreaks → ∀ j < cellCount S.mesh.xBreaks, ∀ o ≤ a,
    atFirst (S.mesh.tBreaks.getD i 0 : ℂ) (tDeriv o (S.piece (i - 1) j))
      = atFirst (S.mesh.tBreaks.getD i 0 : ℂ) (tDeriv o (S.piece i j))
  x_joins : ∀ j, 1 ≤ j → j < cellCount S.mesh.xBreaks → ∀ i < cellCount S.mesh.tBreaks, ∀ o ≤ a,
    atSecond (S.mesh.xBreaks.getD j 0 : ℂ) (xDeriv o (S.piece i (j - 1)))
      = atSecond (S.mesh.xBreaks.getD j 0 : ℂ) (xDeriv o (S.piece i j))

structure IsJoinedScalar (a : ℕ) (S : ChartScalar) : Prop where
  upper : SplineJoins a S.upper
  lower : SplineJoins a S.lower
  same_t : S.upper.mesh.tBreaks = S.lower.mesh.tBreaks
  plane_joins : ∀ i < cellCount S.upper.mesh.tBreaks, ∀ o ≤ a,
    atSecond 0 (xDeriv o (S.upper.piece i 0))
      = MvPolynomial.C ((-1 : ℂ) ^ o) * atSecond 0 (xDeriv o (S.lower.piece i 0))

def IsConstantCore (tStar : ℝ) (S : ChartScalar) : Prop :=
  0 < tStar ∧ tStar ∈ S.upper.mesh.tBreaks ∧ ∃ v : ℂ, ∀ i < cellCount S.upper.mesh.tBreaks,
    S.upper.mesh.tBreaks.getD (i + 1) 1 ≤ tStar →
      (∀ j < cellCount S.upper.mesh.xBreaks, S.upper.piece i j = MvPolynomial.C v) ∧
      ∀ j < cellCount S.lower.mesh.xBreaks, S.lower.piece i j = MvPolynomial.C v

def IsFlatAtOrigin (S : ChartScalar) : Prop :=
  ∃ v : ℂ, (∀ j < cellCount S.upper.mesh.xBreaks, atFirst 0 (S.upper.piece 0 j) = MvPolynomial.C v) ∧
    ∀ j < cellCount S.lower.mesh.xBreaks, atFirst 0 (S.lower.piece 0 j) = MvPolynomial.C v

def HasNonnegValues (S : ChartScalar) : Prop :=
  ∀ t x : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ x → x ≤ 1 →
    0 ≤ (S.upper.evalHalf t x).re ∧ 0 ≤ (S.lower.evalHalf t x).re

structure StepDatum where
  mesh : TensorMesh
  upper : ℕ → ℕ → ℝ
  lower : ℕ → ℕ → ℝ
  decay : ℤ

namespace StepDatum

def upperValue (P : ChartParams) (S : StepDatum) (y : Space) : ℝ :=
  S.upper (CellCert.GivenFields.cellIndex S.mesh.tBreaks (chartT P y))
    (CellCert.GivenFields.cellIndex S.mesh.xBreaks (heightRatio y))

def lowerValue (P : ChartParams) (S : StepDatum) (y : Space) : ℝ :=
  S.lower (CellCert.GivenFields.cellIndex S.mesh.tBreaks (chartT P y))
    (CellCert.GivenFields.cellIndex S.mesh.xBreaks (-heightRatio y))

def eval (P : ChartParams) (S : StepDatum) (y : Space) : ℝ :=
  (1 - chartT P y) ^ S.decay *
    (if 0 ≤ y 2 then S.upperValue P y else S.lowerValue P y)

def mirror (S : StepDatum) : StepDatum := ⟨S.mesh, S.lower, S.upper, S.decay⟩

end StepDatum

def IsPositiveStep (S : StepDatum) : Prop :=
  IsTensorMesh S.mesh ∧ ∀ i j, i < cellCount S.mesh.tBreaks → j < cellCount S.mesh.xBreaks →
    0 < S.upper i j ∧ 0 < S.lower i j

structure EpsGiven where
  modes : Set (ℤ × ℤ)
  weight : ChartScalar
  share1 : StepDatum
  share2 : StepDatum
  len : StepDatum
  t0 : StepDatum
  t1 : StepDatum
  t2 : StepDatum
  t3 : StepDatum
  scale : StepDatum

structure MuGiven where
  modes : Set (ℤ × ℤ)
  weight : ChartScalar
  share : StepDatum
  t4 : StepDatum
  eta : ℝ

def EpsGiven.mirror (e : EpsGiven) : EpsGiven :=
  ⟨flipLabel '' e.modes, e.weight.mirror, e.share1.mirror, e.share2.mirror, e.len.mirror, e.t0.mirror,
    e.t1.mirror, e.t2.mirror, e.t3.mirror, e.scale.mirror⟩

def MuGiven.mirror (u : MuGiven) : MuGiven :=
  ⟨flipLabel '' u.modes, u.weight.mirror, u.share.mirror, u.t4.mirror, u.eta⟩

structure WeightValues (C : Type) (nE nM : ℕ) where
  chart : ChartParams
  centralRadius : ℝ
  classOf : ℤ × ℤ → C
  strainWeight : C → ChartScalar
  vorticityWeight : C → ChartScalar
  eps : Fin nE → EpsGiven
  mu : Fin nM → MuGiven
  c : ℝ
  cμ : ℝ

namespace WeightValues

variable {C : Type} {nE nM : ℕ} (W : WeightValues C nE nM)

def epsPiece (frame : ℝ) (speed : Space → ℝ) (e : EpsGiven) (P : ChartParams) : EpsPiece where
  modes := e.modes
  frame := frame
  wt := e.weight.eval P
  share1 := e.share1.eval P
  share2 := e.share2.eval P
  len := e.len.eval P
  t0 := e.t0.eval P
  t1 := e.t1.eval P
  t2 := e.t2.eval P
  t3 := e.t3.eval P
  scale := e.scale.eval P
  speed := speed

def muPiece (frame : ℝ) (speed : Space → ℝ) (u : MuGiven) (P : ChartParams) : MuPiece where
  modes := u.modes
  frame := frame
  wt := u.weight.eval P
  share := u.share.eval P
  t4 := u.t4.eval P
  eta := u.eta
  speed := speed

def pieces (epsFrame : Fin nE → ℝ) (muFrame : Fin nM → ℝ) (epsSpeed : Fin nE → Space → ℝ)
    (muSpeed : Fin nM → Space → ℝ) : PieceWeights C nE nM where
  classOf := W.classOf
  convD c := (W.strainWeight c).eval W.chart
  convZ c := (W.vorticityWeight c).eval W.chart
  epsP β := epsPiece (epsFrame β) (epsSpeed β) (W.eps β) W.chart
  muP β := muPiece (muFrame β) (muSpeed β) (W.mu β) W.chart
  c := W.c
  cμ := W.cμ

end WeightValues

structure IsWeightValues {C : Type} {nE nM : ℕ} (W : WeightValues C nE nM) : Prop where
  classes_finite : Finite C
  chart_valid : IsChartParams W.chart
  c_pos : 0 < W.c
  c_lt_one : W.c < 1
  cμ_pos : 0 < W.cμ
  cμ_lt_one : W.cμ < 1
  strain_joined : ∀ c, IsJoinedScalar 2 (W.strainWeight c)
  strain_core : ∀ c, IsConstantCore W.centralRadius (W.strainWeight c)
  strain_decay : ∀ c, (W.strainWeight c).decay = 0
  strain_nonneg : ∀ c, HasNonnegValues (W.strainWeight c)
  vorticity_joined : ∀ c, IsJoinedScalar 2 (W.vorticityWeight c)
  vorticity_core : ∀ c, IsConstantCore W.centralRadius (W.vorticityWeight c)
  vorticity_decay : ∀ c, (W.vorticityWeight c).decay = 0
  eps_joined : ∀ β, IsJoinedScalar 0 (W.eps β).weight
  eps_flat : ∀ β, IsFlatAtOrigin (W.eps β).weight
  eps_decay : ∀ β, (W.eps β).weight.decay = 1
  eps_nonneg : ∀ β, HasNonnegValues (W.eps β).weight
  eps_steps : ∀ β, IsPositiveStep (W.eps β).share1 ∧ IsPositiveStep (W.eps β).share2 ∧
    IsPositiveStep (W.eps β).len ∧ IsPositiveStep (W.eps β).t0 ∧ IsPositiveStep (W.eps β).t1 ∧
    IsPositiveStep (W.eps β).t2 ∧ IsPositiveStep (W.eps β).t3 ∧ IsPositiveStep (W.eps β).scale
  mu_joined : ∀ β, IsJoinedScalar 0 (W.mu β).weight
  mu_flat : ∀ β, IsFlatAtOrigin (W.mu β).weight
  mu_decay : ∀ β, (W.mu β).weight.decay = 2
  mu_nonneg : ∀ β, HasNonnegValues (W.mu β).weight
  mu_steps : ∀ β, IsPositiveStep (W.mu β).share ∧ IsPositiveStep (W.mu β).t4
  mu_eta_pos : ∀ β, 0 < (W.mu β).eta
  class_neg : ∀ ι, W.strainWeight (W.classOf (-ι)) = W.strainWeight (W.classOf ι) ∧
    W.vorticityWeight (W.classOf (-ι)) = W.vorticityWeight (W.classOf ι)

structure IsFlipClosedValues {C : Type} {nE nM : ℕ} (W : WeightValues C nE nM)
    (epsMirror : Equiv.Perm (Fin nE)) (muMirror : Equiv.Perm (Fin nM)) : Prop where
  strain_flip : ∀ ι, W.strainWeight (W.classOf (flipLabel ι)) = (W.strainWeight (W.classOf ι)).mirror
  vorticity_flip : ∀ ι, W.vorticityWeight (W.classOf (flipLabel ι)) = (W.vorticityWeight (W.classOf ι)).mirror
  eps_flip : ∀ β, W.eps (epsMirror β) = (W.eps β).mirror
  mu_flip : ∀ β, W.mu (muMirror β) = (W.mu β).mirror

structure IsWeightInstance {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (W : WeightValues C nE nM) (epsFrame : (Fin k → ℝ) → Fin nE → ℝ) (muFrame : (Fin k → ℝ) → Fin nM → ℝ)
    (epsSpeed : Fin nE → Space → ℝ) (muSpeed : Fin nM → Space → ℝ)
    (epsMirror : Equiv.Perm (Fin nE)) (muMirror : Equiv.Perm (Fin nM)) : Prop where
  values : IsWeightValues W
  flip : IsFlipClosedValues W epsMirror muMirror
  pieces_eq : ∀ q ∈ D.cert.params, D.pieces q = W.pieces (epsFrame q) (muFrame q) epsSpeed muSpeed
  c_eq : W.c = D.coercivity
  eps_frame_flip : ∀ q β, epsFrame q (epsMirror β) = -epsFrame q β
  mu_frame_flip : ∀ q β, muFrame q (muMirror β) = -muFrame q β
  eps_speed_flip : ∀ β y, epsSpeed (epsMirror β) (flipPoint y) = epsSpeed β y
  mu_speed_flip : ∀ β y, muSpeed (muMirror β) (flipPoint y) = muSpeed β y

structure ActuatorShapeFacts (m : ℕ) (S : Finset (ℤ × ℤ)) (b : ℝ → Space → Space) : Prop where
  measurable : AEStronglyMeasurable (fun z : ℝ × Space => b z.1 z.2) volume
  periodic : IsTimePeriodic b
  bounded_support : ∃ B R : ℝ, ∀ σ y, ‖b σ y‖ ≤ B ∧ (R < ‖y‖ → b σ y = 0)
  square_finite : periodLIntegral (fun σ y => ‖b σ y‖ ^ 2) < ⊤
  gradient_measurable : AEStronglyMeasurable (fun z : ℝ × Space => gradField b z.1 z.2) volume
  gradient_periodic : IsTimePeriodic (gradField b)
  gradient_finite : periodLIntegral (fun σ y => matSq (gradField b σ y)) < ⊤
  weak_gradient : ∀ σ, IsWeakGradient (b σ) (gradField b σ)
  modes_in : ∀ ξ σ y, (pointPlane y).1 ≠ 0 → modeVel ξ b σ y ≠ 0 →
    ∃ ι ∈ S, labelHarmonic m ι = ξ ∨ labelHarmonic m ι = -ξ
  invariant : ∀ᵐ z : ℝ × Space,
    b (z.1 + 1 / 2) (axialRot (Real.pi / m) z.2) = axialRot (Real.pi / m) (b z.1 z.2) ∧
    b z.1 (flipPoint z.2) = flipPoint (b z.1 z.2)

structure IsActuatorInstance {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (modes : Fin k → Finset (ℤ × ℤ)) (jmax : ℕ) : Prop where
  azimuth_pos : 0 < D.azimuthOrder
  modes_bound : ∀ i, ∀ ι ∈ modes i, |ι.2| ≤ jmax ∧ |ι.2 - ι.1| ≤ jmax
  eps_avoid : ∀ q ∈ D.cert.params, ∀ β, ∀ ι : ℤ × ℤ, |ι.2| ≤ jmax → |ι.2 - ι.1| ≤ jmax →
    ¬ PieceWeights.inPiece ((D.pieces q).epsP β).modes (labelHarmonic D.azimuthOrder ι)
  mu_avoid : ∀ q ∈ D.cert.params, ∀ β, ∀ ι : ℤ × ℤ, |ι.2| ≤ jmax → |ι.2 - ι.1| ≤ jmax →
    ¬ PieceWeights.inPiece ((D.pieces q).muP β).modes (labelHarmonic D.azimuthOrder ι)

def GeneratedByClassSymmetries {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) : Prop :=
  ∀ γ ∈ D.cert.symmetries, ∃ (a : ℕ) (b : Bool) (j : ℤ),
    (∀ y, γ.1 y = axialRot (a * (Real.pi / D.azimuthOrder)) (if b then flipPoint y else y)) ∧
      γ.2 = a / 2 + j

structure IsPinInstance {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) : Prop where
  mesh_valid : IsCellMesh D.mesh
  pin_eq : D.cert.pin = D.pinField
  closed : ∀ i, (D.pinValues i).IsConjugateClosed D.mesh.box

structure InstanceData (k : ℕ) (C : Type) (nE nM : ℕ) where
  weights : WeightValues C nE nM
  epsFrame : (Fin k → ℝ) → Fin nE → ℝ
  muFrame : (Fin k → ℝ) → Fin nM → ℝ
  epsSpeed : Fin nE → Space → ℝ
  muSpeed : Fin nM → Space → ℝ
  epsMirror : Equiv.Perm (Fin nE)
  muMirror : Equiv.Perm (Fin nM)
  rowWeightMax : ℝ
  actuatorModes : Fin k → Finset (ℤ × ℤ)
  actuatorRange : ℕ

structure IsInstanceEntry {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (X : InstanceData k C nE nM) : Prop where
  rows : IsRowInstance D X.rowWeightMax
  weights : IsWeightInstance D X.weights X.epsFrame X.muFrame X.epsSpeed X.muSpeed X.epsMirror X.muMirror
  actuators : IsActuatorInstance D X.actuatorModes X.actuatorRange
  pins : IsPinInstance D
  symmetries : GeneratedByClassSymmetries D

end Instance

end CertCell

end Breakdown

end
end

section

open scoped ContDiff

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open CellCert.GivenFields (Spline TensorMesh cellCount atFirst atSecond tDeriv xDeriv weightPoly radialScale
  heightDeriv heightRatio radialVec polarVecQ azimVecQ)

structure FieldKey where
  label : ℤ × ℤ
  phaseIndex : ℤ
  deriving DecidableEq

namespace FieldKey

def negKey (κ : FieldKey) : FieldKey := ⟨-κ.label, -κ.phaseIndex⟩

def flipKey (κ : FieldKey) : FieldKey := ⟨labelFlip κ.label, κ.phaseIndex⟩

end FieldKey

structure IsFullMesh (M : TensorMesh) : Prop where
  t_sorted : M.tBreaks.Pairwise (· < ·)
  x_sorted : M.xBreaks.Pairwise (· < ·)
  t_first : M.tBreaks.head? = some 0
  t_last : M.tBreaks.getLast? = some 1
  x_first : M.xBreaks.head? = some (-1)
  x_last : M.xBreaks.getLast? = some 1

structure IsJoinedSpline (a b : ℕ) (S : Spline) : Prop where
  mesh : IsFullMesh S.mesh
  t_joins : ∀ i, 1 ≤ i → i < cellCount S.mesh.tBreaks → ∀ j < cellCount S.mesh.xBreaks, ∀ o ≤ a,
    atFirst (S.mesh.tBreaks.getD i 0 : ℂ) (tDeriv o (S.piece (i - 1) j)) =
      atFirst (S.mesh.tBreaks.getD i 0 : ℂ) (tDeriv o (S.piece i j))
  x_joins : ∀ j, 1 ≤ j → j < cellCount S.mesh.xBreaks → ∀ i < cellCount S.mesh.tBreaks, ∀ o ≤ b,
    atSecond (S.mesh.xBreaks.getD j 0 : ℂ) (xDeriv o (S.piece i (j - 1))) =
      atSecond (S.mesh.xBreaks.getD j 0 : ℂ) (xDeriv o (S.piece i j))

def reflectPoly (P : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.bind₁ (fun k => if k = 0 then MvPolynomial.X 0 else -MvPolynomial.X 1) P

def reflectSpline (odd : Bool) (S : Spline) : Spline :=
  ⟨⟨S.mesh.tBreaks, (S.mesh.xBreaks.map Neg.neg).reverse⟩,
    fun i j => MvPolynomial.C (if odd then -1 else 1 : ℂ) *
      reflectPoly (S.piece i (cellCount S.mesh.xBreaks - 1 - j))⟩

structure SplineAgrees (S T : Spline) : Prop where
  mesh_eq : S.mesh = T.mesh
  piece_eq : ∀ i < cellCount S.mesh.tBreaks, ∀ j < cellCount S.mesh.xBreaks, S.piece i j = T.piece i j

structure KeyAmp where
  radial : Spline
  polar : Spline
  stream : Spline
  swirl : Spline
  axisCoef : ℂ
  lowOrder : ℕ
  highOrder : ℕ

namespace KeyAmp

def conj (A : KeyAmp) : KeyAmp :=
  ⟨A.radial.conj, A.polar.conj, A.stream.conj, A.swirl.conj, starRingEnd ℂ A.axisCoef, A.lowOrder, A.highOrder⟩

def reflect (A : KeyAmp) : KeyAmp :=
  ⟨reflectSpline false A.radial, reflectSpline true A.polar, reflectSpline true A.stream,
    reflectSpline true A.swirl, A.axisCoef, A.lowOrder, A.highOrder⟩

end KeyAmp

inductive JetDof where
  | node (k p : ℕ)
  | bubble (i s : ℕ)
  deriving DecidableEq

structure JetAxis where
  breaks : List ℝ
  depth : ℕ
  bubbleCount : ℕ

def jetUnit (n p : ℕ) : Polynomial ℂ :=
  Polynomial.C ((p.factorial : ℂ)⁻¹) * Polynomial.X ^ p * (1 - Polynomial.X) ^ n *
    ∑ s ∈ Finset.range (n - p), Polynomial.C ((Nat.choose (n - 1 + s) s : ℕ) : ℂ) * Polynomial.X ^ s

def nodalLeft (n p : ℕ) (a b : ℝ) : Polynomial ℂ :=
  Polynomial.C (((b - a) ^ p : ℝ) : ℂ) *
    (jetUnit n p).comp (Polynomial.C (((b - a)⁻¹ : ℝ) : ℂ) * (Polynomial.X - Polynomial.C (a : ℂ)))

def nodalRight (n p : ℕ) (a b : ℝ) : Polynomial ℂ :=
  Polynomial.C (((a - b) ^ p : ℝ) : ℂ) *
    (jetUnit n p).comp (Polynomial.C (((b - a)⁻¹ : ℝ) : ℂ) * (Polynomial.C (b : ℂ) - Polynomial.X))

def bubblePoly (n s : ℕ) (a b : ℝ) : Polynomial ℂ :=
  ((Polynomial.X - Polynomial.C (a : ℂ)) * (Polynomial.C (b : ℂ) - Polynomial.X)) ^ n *
    (Polynomial.X - Polynomial.C (((a + b) / 2 : ℝ) : ℂ)) ^ s

namespace JetAxis

def dofPoly (A : JetAxis) (i : ℕ) : JetDof → Polynomial ℂ
  | .node k p =>
    if p < A.depth then
      (if k = i then nodalLeft A.depth p (A.breaks.getD i 0) (A.breaks.getD (i + 1) 0)
        else if k = i + 1 then nodalRight A.depth p (A.breaks.getD i 0) (A.breaks.getD (i + 1) 0) else 0)
    else 0
  | .bubble i' s =>
    if i' = i ∧ s < A.bubbleCount then bubblePoly A.depth s (A.breaks.getD i 0) (A.breaks.getD (i + 1) 0) else 0

def dofs (A : JetAxis) : Finset JetDof :=
  ((Finset.range (cellCount A.breaks + 1)) ×ˢ (Finset.range A.depth)).image (fun kp => JetDof.node kp.1 kp.2) ∪
    ((Finset.range (cellCount A.breaks)) ×ˢ (Finset.range A.bubbleCount)).image
      (fun is => JetDof.bubble is.1 is.2)

def reflectDof (A : JetAxis) : JetDof → JetDof
  | .node k p => .node (cellCount A.breaks - k) p
  | .bubble i s => .bubble (cellCount A.breaks - 1 - i) s

def dofSign : JetDof → ℂ
  | .node _ p => (-1) ^ p
  | .bubble _ s => (-1) ^ s

end JetAxis

structure IsJetAxis (A : JetAxis) (lo hi : ℝ) : Prop where
  sorted : A.breaks.Pairwise (· < ·)
  first : A.breaks.head? = some lo
  last : A.breaks.getLast? = some hi
  depth_pos : 1 ≤ A.depth

def IsSymmetricAxis (A : JetAxis) : Prop := (A.breaks.map Neg.neg).reverse = A.breaks

structure JetSpline where
  tAxis : JetAxis
  xAxis : JetAxis
  coef : JetDof → JetDof → ℂ

def embedFirst (P : Polynomial ℂ) : MvPolynomial (Fin 2) ℂ := Polynomial.aeval (MvPolynomial.X 0) P

def embedSecond (P : Polynomial ℂ) : MvPolynomial (Fin 2) ℂ := Polynomial.aeval (MvPolynomial.X 1) P

namespace JetSpline

def toSpline (H : JetSpline) : Spline :=
  ⟨⟨H.tAxis.breaks, H.xAxis.breaks⟩, fun i j => ∑ d ∈ H.tAxis.dofs, ∑ e ∈ H.xAxis.dofs,
    MvPolynomial.C (H.coef d e) * embedFirst (H.tAxis.dofPoly i d) * embedSecond (H.xAxis.dofPoly j e)⟩

def IsReflectFixed (odd : Bool) (H : JetSpline) : Prop :=
  ∀ d, ∀ e ∈ H.xAxis.dofs, H.coef d (H.xAxis.reflectDof e) = (if odd then -1 else 1) * JetAxis.dofSign e * H.coef d e

def IsConjReflectFixed (odd : Bool) (H : JetSpline) : Prop :=
  ∀ d, ∀ e ∈ H.xAxis.dofs, H.coef d (H.xAxis.reflectDof e) =
    (if odd then -1 else 1) * JetAxis.dofSign e * starRingEnd ℂ (H.coef d e)

def VanishesAtStart (H : JetSpline) : Prop := ∀ e, H.coef (JetDof.node 0 0) e = 0

end JetSpline

structure OriginProfile where
  poly : Polynomial ℝ
  edge : ℝ
  tail : ℝ

def OriginProfile.eval (g : OriginProfile) (t : ℝ) : ℝ := if t ≤ g.edge then g.poly.eval t else g.tail

structure IsOriginProfile (g : OriginProfile) : Prop where
  edge_pos : 0 < g.edge
  edge_le : g.edge ≤ 1
  at_zero : g.poly.eval 0 = 1
  joins : g.edge < 1 → ∀ o ≤ 2, (Polynomial.derivative^[o] g.poly).eval g.edge = if o = 0 then g.tail else 0

structure IsRadialPhase (f : ℝ → ℝ) : Prop where
  smooth : ∃ δ > 0, ContDiffOn ℝ 3 f (Set.Ioi (-δ))
  scaled_bounded : ∃ B : ℝ, ∀ s, 0 ≤ s → |s * deriv f s| ≤ B ∧ |s ^ 2 * iteratedDeriv 2 f s| ≤ B ∧
    |s ^ 3 * iteratedDeriv 3 f s| ≤ B

structure ShapeParams where
  chartLength : ℝ
  azimuthOrder : ℕ
  radialPhase : ℝ → ℝ
  origin : OriginProfile

structure IsShapeParams (P : ShapeParams) : Prop where
  chartLength_pos : 0 < P.chartLength
  azimuthOrder_pos : 0 < P.azimuthOrder
  phase : IsRadialPhase P.radialPhase
  origin : IsOriginProfile P.origin

def chartCoord (P : ShapeParams) (y : Space) : ℝ := ‖y‖ / (‖y‖ + P.chartLength)

def chartRadius (P : ShapeParams) (t : ℝ) : ℝ := P.chartLength * t / (1 - t)

def phaseSlope (P : ShapeParams) (t : ℝ) : ℝ :=
  2 * chartRadius P t ^ 2 * deriv P.radialPhase (chartRadius P t ^ 2)

def shiftedScale (P : ShapeParams) (j : ℤ) (f : ℝ → ℝ → ℂ) (t x : ℝ) : ℂ :=
  radialScale f t x + Complex.I * (((j : ℝ) * phaseSlope P t : ℝ) : ℂ) * f t x

def polarFactor (x : ℝ) : ℂ := ((1 - x ^ 2 : ℝ) : ℂ)

def axisFactor (x : ℝ) : ℂ := (((1 - x ^ 2) ^ 2 : ℝ) : ℂ)

def streamValue (P : ShapeParams) (A : KeyAmp) (t x : ℝ) : ℂ :=
  A.axisCoef * ((P.origin.eval t * x : ℝ) : ℂ) + A.stream.evalHalf t x

def reducedComps (P : ShapeParams) (κ : FieldKey) (A : KeyAmp) (t x : ℝ) : Fin 3 → ℂ :=
  if κ.label.1 = 0 then
    let p := fun t' : ℝ => weightPoly 1 A.highOrder t'
    ![-(p t * heightDeriv (fun t' x' => polarFactor x' * streamValue P A t' x') t x),
      -(shiftedScale P κ.phaseIndex (fun t' x' => p t' * streamValue P A t' x') t x +
        2 * (p t * streamValue P A t x)),
      p t * A.swirl.evalHalf t x]
  else
    let ur := fun t' x' : ℝ => weightPoly A.lowOrder A.highOrder t' * axisFactor x' * A.radial.evalHalf t' x'
    let uθ := fun t' x' : ℝ => weightPoly A.lowOrder A.highOrder t' * axisFactor x' * A.polar.evalHalf t' x'
    ![ur t x, uθ t x,
      (Complex.I / (labelAzimuth P.azimuthOrder κ.label : ℂ)) *
        (shiftedScale P κ.phaseIndex ur t x + 2 * ur t x -
          heightDeriv (fun t' x' => polarFactor x' * uθ t' x') t x)]

def keyPhase (P : ShapeParams) (κ : FieldKey) (σ : ℝ) (y : Space) : ℂ :=
  Complex.exp (((2 * Real.pi * (labelTime κ.label : ℝ) * σ +
    (labelAzimuth P.azimuthOrder κ.label : ℝ) * pointAngle y +
      (κ.phaseIndex : ℝ) * P.radialPhase (‖y‖ ^ 2) : ℝ) : ℂ) * Complex.I)

def keyVector (P : ShapeParams) (κ : FieldKey) (A : KeyAmp) (σ : ℝ) (y : Space) : Fin 3 → ℂ :=
  fun i => keyPhase P κ σ y *
    (reducedComps P κ A (chartCoord P y) (heightRatio y) 0 * (radialVec y i : ℂ) +
      reducedComps P κ A (chartCoord P y) (heightRatio y) 1 * (polarVecQ y i : ℂ) +
      reducedComps P κ A (chartCoord P y) (heightRatio y) 2 * (azimVecQ y i : ℂ))

def keyHess (P : ShapeParams) (κ : FieldKey) (A : KeyAmp) (σ : ℝ) (y : Space) :
    Space →L[ℝ] Space →L[ℝ] (Fin 3 → ℂ) :=
  fderiv ℝ (fun x => fderiv ℝ (keyVector P κ A σ) x) y

structure TimeFieldData where
  keys : Finset FieldKey
  amp : FieldKey → KeyAmp

def complexField (P : ShapeParams) (D : TimeFieldData) (σ : ℝ) (y : Space) : Fin 3 → ℂ :=
  ∑ κ ∈ D.keys, keyVector P κ (D.amp κ) σ y

def realPartVec : (Fin 3 → ℂ) →L[ℝ] Space :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) i))

def shapeInfoField (P : ShapeParams) (D : TimeFieldData) : ℝ → Space → Space :=
  fun σ y => realPartVec (complexField P D σ y)

def shapeHess (P : ShapeParams) (D : TimeFieldData) : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space) :=
  fun σ y => ∑ κ ∈ D.keys,
    (ContinuousLinearMap.compL ℝ Space (Fin 3 → ℂ) Space realPartVec).comp (keyHess P κ (D.amp κ) σ y)

def harmonicsOf (m : ℕ) (D : TimeFieldData) : Finset (ℤ × ℤ) :=
  D.keys.image fun κ => labelHarmonic m κ.label

def labelsOf (D : TimeFieldData) : Finset (ℤ × ℤ) := D.keys.image FieldKey.label

structure IsTimeFieldData (D : TimeFieldData) : Prop where
  keys_neg : ∀ κ, κ ∈ D.keys ↔ κ.negKey ∈ D.keys
  keys_flip : ∀ κ, κ ∈ D.keys ↔ κ.flipKey ∈ D.keys
  neg_radial : ∀ κ ∈ D.keys, κ.label.1 ≠ 0 → SplineAgrees (D.amp κ.negKey).radial (D.amp κ).radial.conj
  neg_polar : ∀ κ ∈ D.keys, κ.label.1 ≠ 0 → SplineAgrees (D.amp κ.negKey).polar (D.amp κ).polar.conj
  neg_stream : ∀ κ ∈ D.keys, κ.label.1 = 0 → SplineAgrees (D.amp κ.negKey).stream (D.amp κ).stream.conj
  neg_swirl : ∀ κ ∈ D.keys, κ.label.1 = 0 → SplineAgrees (D.amp κ.negKey).swirl (D.amp κ).swirl.conj
  neg_axisCoef : ∀ κ ∈ D.keys, κ.label.1 = 0 → (D.amp κ.negKey).axisCoef = starRingEnd ℂ (D.amp κ).axisCoef
  neg_orders : ∀ κ ∈ D.keys, (D.amp κ.negKey).lowOrder = (D.amp κ).lowOrder ∧
    (D.amp κ.negKey).highOrder = (D.amp κ).highOrder
  flip_radial : ∀ κ ∈ D.keys, κ.label.1 ≠ 0 →
    SplineAgrees (D.amp κ.flipKey).radial (reflectSpline false (D.amp κ).radial)
  flip_polar : ∀ κ ∈ D.keys, κ.label.1 ≠ 0 →
    SplineAgrees (D.amp κ.flipKey).polar (reflectSpline true (D.amp κ).polar)
  flip_orders : ∀ κ ∈ D.keys, (D.amp κ.flipKey).lowOrder = (D.amp κ).lowOrder ∧
    (D.amp κ.flipKey).highOrder = (D.amp κ).highOrder
  stream_odd : ∀ κ ∈ D.keys, κ.label.1 = 0 → SplineAgrees (D.amp κ).stream (reflectSpline true (D.amp κ).stream)
  swirl_odd : ∀ κ ∈ D.keys, κ.label.1 = 0 → SplineAgrees (D.amp κ).swirl (reflectSpline true (D.amp κ).swirl)
  radial_class : ∀ κ ∈ D.keys, κ.label.1 ≠ 0 → IsJoinedSpline 2 1 (D.amp κ).radial
  polar_class : ∀ κ ∈ D.keys, κ.label.1 ≠ 0 → IsJoinedSpline 1 2 (D.amp κ).polar
  lowOrder_ge : ∀ κ ∈ D.keys, κ.label.1 ≠ 0 → 2 ≤ (D.amp κ).lowOrder
  stream_class : ∀ κ ∈ D.keys, κ.label.1 = 0 → IsJoinedSpline 2 2 (D.amp κ).stream
  swirl_class : ∀ κ ∈ D.keys, κ.label.1 = 0 → IsJoinedSpline 1 1 (D.amp κ).swirl
  stream_origin : ∀ κ ∈ D.keys, κ.label.1 = 0 → ∀ j < cellCount (D.amp κ).stream.mesh.xBreaks,
    atFirst 0 ((D.amp κ).stream.piece 0 j) = 0
  swirl_origin : ∀ κ ∈ D.keys, κ.label.1 = 0 → ∀ j < cellCount (D.amp κ).swirl.mesh.xBreaks,
    atFirst 0 ((D.amp κ).swirl.piece 0 j) = 0
  highOrder_pos : ∀ κ ∈ D.keys, 1 ≤ (D.amp κ).highOrder

structure IsCompactTimeFieldData (tb : ℝ) (D : TimeFieldData) : Prop where
  field : IsTimeFieldData D
  tb_lt : tb < 1
  typeOne_vanish : ∀ κ ∈ D.keys, κ.label.1 ≠ 0 →
    (D.amp κ).radial.VanishesFrom tb ∧ (D.amp κ).polar.VanishesFrom tb
  typeTwo_vanish : ∀ κ ∈ D.keys, κ.label.1 = 0 →
    (D.amp κ).stream.VanishesFrom tb ∧ (D.amp κ).swirl.VanishesFrom tb
  typeOne_edge : ∀ κ ∈ D.keys, κ.label.1 ≠ 0 →
    (∃ b ∈ (D.amp κ).radial.mesh.tBreaks, tb ≤ b ∧ b < 1) ∧ (∃ b ∈ (D.amp κ).polar.mesh.tBreaks, tb ≤ b ∧ b < 1)
  typeTwo_edge : ∀ κ ∈ D.keys, κ.label.1 = 0 →
    (∃ b ∈ (D.amp κ).stream.mesh.tBreaks, tb ≤ b ∧ b < 1) ∧ (∃ b ∈ (D.amp κ).swirl.mesh.tBreaks, tb ≤ b ∧ b < 1)
  axisCoef_zero : ∀ κ ∈ D.keys, κ.label.1 = 0 → (D.amp κ).axisCoef = 0

def orbitClosure (S : Finset FieldKey) : Finset FieldKey :=
  S ∪ S.image FieldKey.negKey ∪ S.image FieldKey.flipKey ∪ S.image (fun κ => κ.flipKey.negKey)

def closureAmp (S : Finset FieldKey) (given : FieldKey → KeyAmp) (κ : FieldKey) : KeyAmp :=
  if κ ∈ S then given κ
  else if κ.negKey ∈ S then (given κ.negKey).conj
  else if κ.flipKey ∈ S then (given κ.flipKey).reflect
  else (given κ.flipKey.negKey).conj.reflect

def closureData (S : Finset FieldKey) (given : FieldKey → KeyAmp) : TimeFieldData :=
  ⟨orbitClosure S, closureAmp S given⟩

end GivenShape

end CertCell

end Breakdown

end
end

section

open scoped ContDiff ENNReal

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open CellCert.GivenFields (Spline cellCount atFirst)

structure GivenShapeEntry (k : ℕ) where
  params : ShapeParams
  model : TimeFieldData
  actuatorParams : Fin k → ShapeParams
  actuators : Fin k → TimeFieldData
  actuatorEdge : Fin k → ℝ

end GivenShape

end CertCell

end Breakdown

end
end

section

open scoped ENNReal ComplexOrder

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace InstanceSplit

open Instance

structure EnclosureAdmissibleClauses {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ)
    (h : HarmonicBounds) (W : ℝ → Space → Space) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (epsSup epsGradSup ratio : ℝ) : Prop where
  ampW_ge : ∀ β ∈ h.harmonics, ∀ σ y, Real.sqrt (cnormSq (modeVel β W σ y)) ≤ h.ampW β y
  ampGradW_ge : ∀ β ∈ h.harmonics, ∀ σ y,
    Real.sqrt (cnormSq (modeGrad β (gradField W) σ y)) ≤ h.ampGradW β y
  ampVort_ge : ∀ β ∈ h.harmonics, ∀ σ y,
    Real.sqrt (cnormSq (curlOfGrad (modeGrad β (gradField W) σ y))) ≤ h.ampVort β y
  ampGradVort_ge : ∀ β ∈ h.harmonics, ∀ σ y,
    Real.sqrt (cnormSq (curlGradOfSecondDeriv (modeSecondDeriv β HW σ y))) ≤ h.ampGradVort β y
  supVort_ge : ∀ σ φ y, ‖curlVec (fderiv ℝ (W σ) (axialRot φ y))‖ ≤ h.supVort y
  supGradVort_ge : ∀ σ φ y, ‖CoerciveWeak.vortGradMap (HW σ (axialRot φ y))‖ ≤ h.supGradVort y
  epsSpeed_ge : ∀ β σ φ y, ‖W σ (axialRot φ y) + (1 / 2 : ℝ) • axialRot φ y
    - (m.epsP β).frame • (-(axialRot φ y 1) • unitVector 0 + axialRot φ y 0 • unitVector 1)‖
      ≤ (m.epsP β).speed y
  muSpeed_ge : ∀ β σ φ y, ‖W σ (axialRot φ y) + (1 / 2 : ℝ) • axialRot φ y
    - (m.muP β).frame • (-(axialRot φ y 1) • unitVector 0 + axialRot φ y 0 • unitVector 1)‖
      ≤ (m.muP β).speed y
  eps_oneSided : ∀ β, ∃ Ωs > 0, ∀ ι ∈ (m.epsP β).modes, Ωs ≤ PieceWeights.frameFreq P (m.epsP β).frame ι
  mu_oneSided : ∀ β, ∃ Ωs > 0, ∀ ι ∈ (m.muP β).modes, Ωs ≤ PieceWeights.frameFreq P (m.muP β).frame ι
  mu_ratio : ∀ y ι, (∑ β : Fin nM, |PieceWeights.sgn (m.muP β).modes ι| * (m.muP β).wt y) ^ 2
    ≤ ratio * ∑ β : Fin nM, |PieceWeights.sgn (m.muP β).modes ι| * |PieceWeights.frameFreq P (m.muP β).frame ι|
      * (m.muP β).wt y
  ratio_nonneg : 0 ≤ ratio
  eps_sum_le : ∀ y, ∑ β : Fin nE, (m.epsP β).wt y ≤ epsSup
  eps_grad_sum_le : ∀ y, ∑ β : Fin nE, PieceWeights.wtGrad (m.epsP β).wt y ≤ epsGradSup
  conv_le : ∀ ι y, m.convD (m.classOf ι) y ≤ 1 - m.shareHat h ι y

structure ValuesFlipClauses {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (h : HarmonicBounds) : Prop where
  amplitudes_flip : ∀ β y, h.ampW (flipLabel β) (flipPoint y) = h.ampW β y
    ∧ h.ampGradW (flipLabel β) (flipPoint y) = h.ampGradW β y
    ∧ h.ampVort (flipLabel β) (flipPoint y) = h.ampVort β y
    ∧ h.ampGradVort (flipLabel β) (flipPoint y) = h.ampGradVort β y
  sups_flip : ∀ y, h.supVort (flipPoint y) = h.supVort y ∧ h.supGradVort (flipPoint y) = h.supGradVort y
  amplitudes_axi : ∀ β φ y, h.ampW β (axialRot φ y) = h.ampW β y
    ∧ h.ampGradW β (axialRot φ y) = h.ampGradW β y
    ∧ h.ampVort β (axialRot φ y) = h.ampVort β y
    ∧ h.ampGradVort β (axialRot φ y) = h.ampGradVort β y
  sups_axi : ∀ φ y, h.supVort (axialRot φ y) = h.supVort y ∧ h.supGradVort (axialRot φ y) = h.supGradVort y
  eps_speed_axi : ∀ β, IsAxisymmetric (m.epsP β).speed
  mu_speed_axi : ∀ β, IsAxisymmetric (m.muP β).speed

end InstanceSplit

end CertCell

end Breakdown

end
end

section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

structure ShapeValuesFacts {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) : Prop where
  period_pos : ∀ q ∈ D.cert.params, 0 < D.cert.period q
  weight_pos : 0 < D.cert.weight
  weight_const : ∀ y, D.cert.weightFn y = D.cert.weight
  harmonics_neg : ∀ q ∈ D.cert.params, ∀ β ∈ (D.bounds q).harmonics, -β ∈ (D.bounds q).harmonics
  harmonics_zero : ∀ q ∈ D.cert.params, ((0, 0) : ℤ × ℤ) ∈ (D.bounds q).harmonics
  harmonics_flip : ∀ q ∈ D.cert.params, ∀ β ∈ (D.bounds q).harmonics, flipLabel β ∈ (D.bounds q).harmonics
  labels_in : ∀ q ∈ D.cert.params, D.givenLabels ⊆ (D.bounds q).harmonics

end GivenShape

end CertCell

end Breakdown

end
end

section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

structure JetKeyData where
  radial : JetSpline
  polar : JetSpline
  stream : JetSpline
  swirl : JetSpline
  axisCoef : ℂ
  lowOrder : ℕ
  highOrder : ℕ

def JetKeyData.toAmp (J : JetKeyData) : KeyAmp :=
  ⟨J.radial.toSpline, J.polar.toSpline, J.stream.toSpline, J.swirl.toSpline, J.axisCoef, J.lowOrder, J.highOrder⟩

structure GivenJetData where
  keys : Finset FieldKey
  data : FieldKey → JetKeyData

def GivenJetData.model (J : GivenJetData) : TimeFieldData :=
  closureData J.keys fun κ => (J.data κ).toAmp

def JetSpline.HasRealCoef (H : JetSpline) : Prop := ∀ d e, starRingEnd ℂ (H.coef d e) = H.coef d e

structure IsJetClass (a b : ℕ) (H : JetSpline) : Prop where
  t_axis : IsJetAxis H.tAxis 0 1
  x_axis : IsJetAxis H.xAxis (-1) 1
  t_depth : a + 1 ≤ H.tAxis.depth
  x_depth : b + 1 ≤ H.xAxis.depth

structure IsGivenJetData (J : GivenJetData) : Prop where
  one_per_orbit : ∀ κ ∈ J.keys, ∀ κ' ∈ J.keys,
    (κ' = κ.negKey ∨ κ' = κ.flipKey ∨ κ' = κ.flipKey.negKey) → κ' = κ
  radial_class : ∀ κ ∈ J.keys, κ.label.1 ≠ 0 → IsJetClass 2 1 (J.data κ).radial
  polar_class : ∀ κ ∈ J.keys, κ.label.1 ≠ 0 → IsJetClass 1 2 (J.data κ).polar
  stream_class : ∀ κ ∈ J.keys, κ.label.1 = 0 → IsJetClass 2 2 (J.data κ).stream
  swirl_class : ∀ κ ∈ J.keys, κ.label.1 = 0 → IsJetClass 1 1 (J.data κ).swirl
  lowOrder_ge : ∀ κ ∈ J.keys, κ.label.1 ≠ 0 → 2 ≤ (J.data κ).lowOrder
  highOrder_pos : ∀ κ ∈ J.keys, 1 ≤ (J.data κ).highOrder
  typeTwo_symmetric : ∀ κ ∈ J.keys, κ.label.1 = 0 →
    IsSymmetricAxis (J.data κ).stream.xAxis ∧ IsSymmetricAxis (J.data κ).swirl.xAxis
  typeTwo_odd : ∀ κ ∈ J.keys, κ.label.1 = 0 →
    (J.data κ).stream.IsReflectFixed true ∧ (J.data κ).swirl.IsReflectFixed true
  typeTwo_start : ∀ κ ∈ J.keys, κ.label.1 = 0 →
    (J.data κ).stream.VanishesAtStart ∧ (J.data κ).swirl.VanishesAtStart
  self_conj : ∀ κ ∈ J.keys, κ.negKey = κ → (J.data κ).stream.HasRealCoef ∧ (J.data κ).swirl.HasRealCoef ∧
    starRingEnd ℂ (J.data κ).axisCoef = (J.data κ).axisCoef
  self_conj_flip : ∀ κ ∈ J.keys, κ.label.1 ≠ 0 → κ.flipKey.negKey = κ →
    IsSymmetricAxis (J.data κ).radial.xAxis ∧ IsSymmetricAxis (J.data κ).polar.xAxis ∧
      (J.data κ).radial.IsConjReflectFixed false ∧ (J.data κ).polar.IsConjReflectFixed true

end GivenShape

end CertCell

end Breakdown

end
end

section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace ScalarShape

open CellCert.GivenFields (ChartParams IsChartParams chartT heightRatio Spline TensorMesh IsTensorMesh
  cellCount cellIndex atFirst atSecond tDeriv xDeriv)

open Instance (ChartScalar SplineJoins IsJoinedScalar IsConstantCore IsFlatAtOrigin HasNonnegValues StepDatum
  IsPositiveStep EpsGiven MuGiven WeightValues IsWeightValues IsFlipClosedValues)

def planeMinEval (P : ChartParams) (S : StepDatum) (y : Space) : ℝ :=
  (1 - chartT P y) ^ S.decay *
    (if y 2 = 0 then min (S.upperValue P y) (S.lowerValue P y)
      else if 0 < y 2 then S.upperValue P y else S.lowerValue P y)

structure ChartBound where
  data : StepDatum
  tPower : ℤ
  originValue : ℝ

namespace ChartBound

def eval (P : ChartParams) (B : ChartBound) (y : Space) : ℝ :=
  if y = 0 then B.originValue else chartT P y ^ B.tPower * planeMinEval P B.data y

end ChartBound

structure BoundValues where
  chart : ChartParams
  harmonics : Finset (ℤ × ℤ)
  ampW : ℤ × ℤ → ChartBound
  ampGradW : ℤ × ℤ → ChartBound
  ampVort : ℤ × ℤ → ChartBound
  ampGradVort : ℤ × ℤ → ChartBound
  supVort : ChartBound
  supGradVort : ChartBound

def BoundValues.bounds (T : BoundValues) : HarmonicBounds where
  harmonics := T.harmonics
  ampW β := (T.ampW β).eval T.chart
  ampGradW β := (T.ampGradW β).eval T.chart
  ampVort β := (T.ampVort β).eval T.chart
  ampGradVort β := (T.ampGradVort β).eval T.chart
  supVort := T.supVort.eval T.chart
  supGradVort := T.supGradVort.eval T.chart

end ScalarShape

end CertCell

end Breakdown

end
end

section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open CellCert.GivenFields (ChartParams)

structure BoundValuesEntry {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) where
  valueSets : (Fin k → ℝ) → ScalarShape.BoundValues
  speedChart : ChartParams
  epsSpeed : Fin nE → ScalarShape.ChartBound
  muSpeed : Fin nM → ScalarShape.ChartBound

structure IsBoundValuesEntry {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (B : BoundValuesEntry D) : Prop where
  bounds_eq : ∀ q ∈ D.cert.params, D.bounds q = (B.valueSets q).bounds
  eps_speed_eq : ∀ q ∈ D.cert.params, ∀ β, ((D.pieces q).epsP β).speed = (B.epsSpeed β).eval B.speedChart
  mu_speed_eq : ∀ q ∈ D.cert.params, ∀ β, ((D.pieces q).muP β).speed = (B.muSpeed β).eval B.speedChart

end GivenShape

end CertCell

end Breakdown

end
end

section

open scoped ENNReal

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace TailBand

open CellCert.CellAnalysis (CellBox radialEigen heightEigen)

open PieceWeights

def tailGain (K : CellBox) (Q : ℕ) (k shift : ℝ) : ℝ :=
  K.innerRadius * min (radialEigen K (Q + 1)) (heightEigen K (Q + 1)) + max (k - shift) 0 ^ 2 / K.r₂

def hessTailGain (K : CellBox) (Q : ℕ) (k : ℝ) : ℝ := tailGain K Q k 2

def curlTailGain (K : CellBox) (Q : ℕ) (k : ℝ) : ℝ := tailGain K Q k 1

def velTailGain (K : CellBox) (Q : ℕ) : ℝ := min (radialEigen K Q) (heightEigen K Q)

structure TailBudget where
  hessFloor : ℝ
  curlGradFloor : ℝ
  curlAbsorb : ℝ
  gradAbsorb : ℝ
  velAbsorb : ℝ
  gradPotential : ℝ
  velPotential : ℝ
  gradLeak : ℝ
  velLeak : ℝ
  globalLeak : ℝ

namespace TailBudget

variable (b : TailBudget) (K : CellBox) (Q : ℕ) (k : ℝ)

def velCharge : ℝ := max (b.velAbsorb + b.velPotential + b.velLeak) 0

def gradCharge : ℝ := b.gradAbsorb + 2 * max (b.curlAbsorb - b.curlGradFloor * curlTailGain K Q k) 0

def Holds : Prop :=
  b.gradCharge K Q k + b.gradPotential + b.gradLeak + b.globalLeak + b.velCharge / velTailGain K Q
    ≤ b.hessFloor * hessTailGain K Q k

end TailBudget

structure PointCoef where
  hess : ℝ
  curlGrad : ℝ
  curl : ℝ
  grad : ℝ
  vel : ℝ
  cross : ℝ

namespace PointCoef

variable (a : PointCoef)

def curlWithGain (k r : ℝ) : ℝ := a.curl + a.curlGrad * max (k - 1) 0 ^ 2 / r ^ 2

def gradFloor (k r : ℝ) : ℝ :=
  a.grad + 2 * min (a.curlWithGain k r) 0 + a.hess * max (k - 2) 0 ^ 2 / r ^ 2

def velWithShift (k r shift : ℝ) : ℝ := a.vel + shift * max (k - 1) 0 ^ 2 / r ^ 2

def PassesTest (k r shift : ℝ) : Prop :=
  0 ≤ a.hess ∧ 0 ≤ shift ∧ 0 ≤ a.gradFloor k r - shift ∧ 0 ≤ a.velWithShift k r shift ∧
    a.cross ^ 2 ≤ 4 * (a.gradFloor k r - shift) * a.velWithShift k r shift

end PointCoef

structure EntryCharges where
  strain : ℝ × ℝ → ℝ
  meanGrad : ℝ × ℝ → ℝ
  waveGrad : ℝ × ℝ → ℝ
  length : ℝ × ℝ → ℝ
  curlCharge : ℝ × ℝ → ℝ
  gradCharge : ℝ × ℝ → ℝ
  velCharge : ℝ × ℝ → ℝ
  stretchConst : ℝ

def PointCoef.withStretch (a : PointCoef)
    (stretchConst strain meanGrad waveGrad len curlCharge gradCharge velCharge : ℝ) : PointCoef where
  hess := a.hess
  curlGrad := a.curlGrad
  curl := a.curl - strain - curlCharge
  grad := a.grad - (stretchConst / 2) * waveGrad * len - gradCharge
  vel := a.vel - (stretchConst / 2) * waveGrad / len - velCharge
  cross := a.cross + stretchConst * meanGrad

def PointCoef.charged (a : PointCoef) (ec : EntryCharges) (p : ℝ × ℝ) : PointCoef :=
  a.withStretch ec.stretchConst (ec.strain p) (ec.meanGrad p) (ec.waveGrad p) (ec.length p) (ec.curlCharge p) (ec.gradCharge p)
    (ec.velCharge p)

def EntryCharges.Covers (ec : EntryCharges) (mc : ModeCharges) (I : Set (ℤ × ℤ)) (Z : Set (ℝ × ℝ)) : Prop :=
  0 ≤ ec.stretchConst ∧ ∀ ι ∈ I, ∀ p ∈ Z, mc.curl ι p ≤ ec.strain p ∧ mc.product ι p ≤ ec.meanGrad p ∧
    mc.gradient ι p ≤ ec.waveGrad p ∧ mc.length ι p = ec.length p ∧ 0 < ec.length p

def ampOf (h : HarmonicBounds) : Fin 4 → ℤ × ℤ → Space → ℝ := ![h.ampW, h.ampGradW, h.ampVort, h.ampGradVort]

def bit (b : Bool) : ℝ := if b then 1 else 0

structure SetPieceBounds (C : Type) (nE nM : ℕ) where
  cls : C
  azimuthLow : ℝ
  epsMember : Fin nE → Bool
  muMember : Fin nM → Bool
  epsFreqLow : Fin nE → ℝ
  muFreqLow : Fin nM → ℝ
  epsInward : Fin nE → Fin 4 → ℝ × ℝ → ℝ
  epsOutward : Fin nE → Fin 4 → ℝ × ℝ → ℝ
  muInward : Fin nM → Fin 4 → ℝ × ℝ → ℝ
  muOutward : Fin nM → Fin 4 → ℝ × ℝ → ℝ

namespace SetPieceBounds

variable {C : Type} {nE nM : ℕ} (B : SetPieceBounds C nE nM) (m : PieceWeights C nE nM) (P : ℝ)
  (h : HarmonicBounds) (w : Space → ℝ)

def shareHatHigh (p : ℝ × ℝ) : ℝ :=
  ∑ β : Fin nE, ((m.epsP β).share1 (planePoint p) * bit (B.epsMember β)
      * ModeWeights.ind (0 < (m.epsP β).wt (planePoint p) + wtGrad (m.epsP β).wt (planePoint p))
    + (m.epsP β).share2 (planePoint p) * ModeWeights.ind (0 < (m.epsP β).wt (planePoint p))
      * B.epsOutward β 0 p / (m.epsP β).scale (planePoint p))

def curlLow (p : ℝ × ℝ) : ℝ :=
  1 / 4 + (∑ β : Fin nE, bit (B.epsMember β) *
      ((m.epsP β).wt (planePoint p) * B.epsFreqLow β
        - ((m.epsP β).wt (planePoint p) * (m.epsP β).speed (planePoint p)
            + wtGrad (m.epsP β).wt (planePoint p)) ^ 2 / (4 * (m.epsP β).share1 (planePoint p))
        - (m.epsP β).wt (planePoint p) ^ 2 * (m.epsP β).scale (planePoint p) * B.epsInward β 0 p
            / (4 * (m.epsP β).share2 (planePoint p))
        - (m.epsP β).wt (planePoint p) * (|(m.epsP β).frame|
          + (1 / 2) * (1 + (m.epsP β).t0 (planePoint p)) * h.supVort (planePoint p)
          + (1 / 2) * (m.epsP β).len (planePoint p) * h.supGradVort (planePoint p)
          + (1 / 2) * (m.epsP β).t1 (planePoint p) * B.epsInward β 1 p
          + (1 / 2) * (m.epsP β).t2 (planePoint p) * B.epsInward β 3 p
          + (1 / 2) * (m.epsP β).t3 (planePoint p) * B.epsInward β 2 p)))
    - (∑ β : Fin nE, (m.epsP β).wt (planePoint p) * B.epsOutward β 1 p / (2 * (m.epsP β).t1 (planePoint p)))
    - m.convZ B.cls (planePoint p)

def gradLow (p : ℝ × ℝ) : ℝ :=
  m.convZ B.cls (planePoint p) - ModeWeights.secondDerivNorm (m.convD B.cls) (planePoint p) - m.c * w (planePoint p)
    - (∑ β : Fin nE, (m.epsP β).wt (planePoint p) * (bit (B.epsMember β) * h.supVort (planePoint p)
        / (2 * (m.epsP β).t0 (planePoint p)) + B.epsOutward β 2 p / (2 * (m.epsP β).t3 (planePoint p))))
    - ∑ β : Fin nM, (bit (B.muMember β)
        * ModeWeights.ind (0 < (m.muP β).wt (planePoint p) + wtGrad (m.muP β).wt (planePoint p))
        * (m.muP β).share (planePoint p)
        + (m.muP β).wt (planePoint p) * B.muOutward β 0 p / (2 * (m.muP β).t4 (planePoint p)))

def velLow (p : ℝ × ℝ) : ℝ :=
  -ModeWeights.secondDerivNorm (m.convZ B.cls) (planePoint p)
    - (∑ β : Fin nE, (m.epsP β).wt (planePoint p) * (bit (B.epsMember β) * h.supGradVort (planePoint p)
        / (2 * (m.epsP β).len (planePoint p)) + B.epsOutward β 3 p / (2 * (m.epsP β).t2 (planePoint p))))
    + (∑ β : Fin nM, bit (B.muMember β) *
        ((1 - m.cμ) * (m.muP β).wt (planePoint p) * B.muFreqLow β
          - ((m.muP β).wt (planePoint p) * (m.muP β).speed (planePoint p)
              + wtGrad (m.muP β).wt (planePoint p)) ^ 2 / (4 * (m.muP β).share (planePoint p))
          - (m.muP β).wt (planePoint p) * |(m.muP β).frame|
          - (1 / 2) * (m.muP β).t4 (planePoint p) * (m.muP β).wt (planePoint p) * B.muInward β 0 p
          - (1 / 2) * (m.muP β).eta * (m.muP β).wt (planePoint p) ^ 2
          - harmonicSum h (planePoint p) ^ 2 / (2 * (m.muP β).eta)))
    - ∑ β : Fin nM, harmonicSum h (planePoint p) * B.muOutward β 1 p / (2 * (m.muP β).eta)

def lowCoef (p : ℝ × ℝ) : PointCoef where
  hess := m.convD B.cls (planePoint p) - m.c
  curlGrad := 1 - B.shareHatHigh m p - m.convD B.cls (planePoint p)
  curl := B.curlLow m h p
  grad := B.gradLow m h w p
  vel := B.velLow m h p
  cross := 0

structure IsValidOn (mm : ℕ) (I : Set (ℤ × ℤ)) (Z : Set (ℝ × ℝ)) : Prop where
  class_eq : ∀ ι ∈ I, m.classOf (labelHarmonic mm ι) = B.cls
  azimuth_ge : ∀ ι ∈ I, B.azimuthLow ≤ |(labelAzimuth mm ι : ℝ)|
  eps_member : ∀ ι ∈ I, ∀ β, (inPiece (m.epsP β).modes (labelHarmonic mm ι) ↔ B.epsMember β = true)
  mu_member : ∀ ι ∈ I, ∀ β, (inPiece (m.muP β).modes (labelHarmonic mm ι) ↔ B.muMember β = true)
  eps_freq : ∀ ι ∈ I, ∀ β, B.epsMember β = true →
    B.epsFreqLow β ≤ |frameFreq P (m.epsP β).frame (labelHarmonic mm ι)|
  mu_freq : ∀ ι ∈ I, ∀ β, B.muMember β = true →
    B.muFreqLow β ≤ |frameFreq P (m.muP β).frame (labelHarmonic mm ι)|
  eps_inward : ∀ ι ∈ I, ∀ p ∈ Z, ∀ β j,
    inward h (m.epsP β).modes (ampOf h j) (labelHarmonic mm ι) (planePoint p) ≤ B.epsInward β j p
  eps_outward : ∀ ι ∈ I, ∀ p ∈ Z, ∀ β j,
    outward h (m.epsP β).modes (ampOf h j) (labelHarmonic mm ι) (planePoint p) ≤ B.epsOutward β j p
  mu_inward : ∀ ι ∈ I, ∀ p ∈ Z, ∀ β j,
    inward h (m.muP β).modes (ampOf h j) (labelHarmonic mm ι) (planePoint p) ≤ B.muInward β j p
  mu_outward : ∀ ι ∈ I, ∀ p ∈ Z, ∀ β j,
    outward h (m.muP β).modes (ampOf h j) (labelHarmonic mm ι) (planePoint p) ≤ B.muOutward β j p

end SetPieceBounds

structure OffModeCondition (C : Type) (nE nM : ℕ) where
  modes : Set (ℤ × ℤ)
  region : Set (ℝ × ℝ)
  charges : EntryCharges
  pieces : SetPieceBounds C nE nM
  shift : ℝ × ℝ → ℝ

structure IsOffModeCondition {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds)
    (w : Space → ℝ) (mc : ModeCharges) (mm : ℕ) (E : OffModeCondition C nE nM) : Prop where
  pieces_valid : E.pieces.IsValidOn m P h mm E.modes E.region
  region_sub : E.region ⊆ halfPlane
  region_measurable : MeasurableSet E.region
  charges_cover : E.charges.Covers mc E.modes E.region
  test : ∀ p ∈ E.region,
    ((E.pieces.lowCoef m h w p).charged E.charges p).PassesTest E.pieces.azimuthLow p.1 (E.shift p)

def planeRadius (p : ℝ × ℝ) : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)

def planeRayRegion (R : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) := {p | p ∈ halfPlane ∧ R p < planeRadius p}

def planeSquareExterior (R : ℝ) : Set (ℝ × ℝ) := {p | p ∈ halfPlane ∧ (R < p.1 ∨ R < p.2)}

structure IsDirectionRadius (R : ℝ × ℝ → ℝ) (R₀ R₁ : ℝ) : Prop where
  measurable : Measurable R
  lower_pos : 0 < R₀
  between : ∀ p, R₀ ≤ R p ∧ R p ≤ R₁
  homogeneous : ∀ (t : ℝ) (p : ℝ × ℝ), 0 < t → R (t • p) = R p

def rayInverseSquareConst (k : ℝ) : ℝ := 1 / 4 + max (k - 1) 0 ^ 2

structure ExteriorCondition (C : Type) (nE nM : ℕ) where
  modes : Set (ℤ × ℤ)
  region : Set (ℝ × ℝ)
  charges : EntryCharges
  pieces : SetPieceBounds C nE nM
  inverseSquareConst : ℝ
  gradLow : ℝ
  velHigh : ℝ
  crossHigh : ℝ

structure IsExteriorCondition {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds)
    (w : Space → ℝ) (mc : ModeCharges) (mm : ℕ) (E : ExteriorCondition C nE nM) : Prop where
  pieces_valid : E.pieces.IsValidOn m P h mm E.modes E.region
  shape : (∃ (R : ℝ × ℝ → ℝ) (R₀ R₁ : ℝ), IsDirectionRadius R R₀ R₁ ∧ E.region = planeRayRegion R ∧
        E.inverseSquareConst ≤ rayInverseSquareConst E.pieces.azimuthLow) ∨
      (∃ R : ℝ, 0 < R ∧ E.region = planeSquareExterior R ∧ E.inverseSquareConst ≤ 2 ∧
        ∀ ι ∈ E.modes, labelAzimuth mm ι = 0)
  inverseSquareConst_pos : 0 < E.inverseSquareConst
  charges_cover : E.charges.Covers mc E.modes E.region
  hess_nonneg : ∀ p ∈ E.region, 0 ≤ (E.pieces.lowCoef m h w p).hess
  grad_floor : ∀ p ∈ E.region,
    E.gradLow ≤ ((E.pieces.lowCoef m h w p).charged E.charges p).gradFloor E.pieces.azimuthLow p.1
  vel_ceiling : ∀ p ∈ E.region,
    planeRadius p ^ 2 * max (-((E.pieces.lowCoef m h w p).charged E.charges p).vel) 0 ≤ E.velHigh
  cross_ceiling : ∀ p ∈ E.region,
    planeRadius p * ((E.pieces.lowCoef m h w p).charged E.charges p).cross ≤ E.crossHigh
  velHigh_nonneg : 0 ≤ E.velHigh
  crossHigh_nonneg : 0 ≤ E.crossHigh
  test : E.velHigh / E.inverseSquareConst + E.crossHigh / Real.sqrt E.inverseSquareConst ≤ E.gradLow

end TailBand

end CertCell

end Breakdown

end
end

section

open scoped ContDiff ENNReal

open MeasureTheory

noncomputable section

namespace Breakdown

namespace AdjointDefect

def secondDeriv (f : Space → Space) (y : Space) : Space →L[ℝ] Space →L[ℝ] Space :=
  fderiv ℝ (fun x => fderiv ℝ f x) y

def matrixDivergence (K : Space → (Space →L[ℝ] Space)) (y : Space) : Space :=
  ∑ i : Fin 3, fderiv ℝ K y (unitVector i) (unitVector i)

def transposeApply (K : Space →L[ℝ] Space) (z : Space) : Space :=
  ∑ i : Fin 3, inner ℝ (K (unitVector i)) z • unitVector i

def timeDerivative (f : ℝ → Space → Space) (σ : ℝ) (y : Space) : Space :=
  deriv (fun s => f s y) σ

def advectionShift (δ ζ : ℝ → Space → Space) (σ : ℝ) (y : Space) : Space :=
  transposeApply (fderiv ℝ (δ σ) y) (ζ σ y) - fderiv ℝ (ζ σ) y (δ σ y)

def adjointTransport (P : ℝ) (W ζ : ℝ → Space → Space) (σ : ℝ) (y : Space) : Space :=
  -(1 / P) • timeDerivative ζ σ y - ζ σ y - (1 / 2 : ℝ) • fderiv ℝ (ζ σ) y y + advectionShift W ζ σ y

structure PotentialData where
  theta : ℝ → Space → Space
  phi : ℝ → Space → Space
  flux : ℝ → Space → (Space →L[ℝ] Space)
  pressure : ℝ → Space → ℝ

def remainderField (w₀ : ℝ) (T : ℝ → Space → Space) (K : ℝ → Space → (Space →L[ℝ] Space))
    (p : PotentialData) (σ : ℝ) (y : Space) : Space :=
  T σ y - matrixDivergence (K σ) y + gradientAt (p.pressure σ) y + secondDerivTrace (secondDeriv (p.theta σ) y)
    + w₀ • secondDerivTrace (secondDeriv (p.phi σ) y) - matrixDivergence (p.flux σ) y

structure PotentialNumbers where
  theta : ℝ
  phiGrad : ℝ
  flux : ℝ
  remainder : ℝ

def potentialDefect (w₀ : ℝ) (n : PotentialNumbers) : ℝ :=
  Real.sqrt (n.theta ^ 2 + (w₀ * n.phiGrad + n.flux + n.remainder) ^ 2 / w₀)

structure PotentialNorms (p : PotentialData) (n : PotentialNumbers) : Prop where
  theta_nonneg : 0 ≤ n.theta
  phiGrad_nonneg : 0 ≤ n.phiGrad
  flux_nonneg : 0 ≤ n.flux
  remainder_nonneg : 0 ≤ n.remainder
  theta_le : periodLIntegral (fun σ y => ‖p.theta σ y‖ ^ 2) ≤ ENNReal.ofReal (n.theta ^ 2)
  phiGrad_le : periodLIntegral (fun σ y => matSq (fderiv ℝ (p.phi σ) y)) ≤ ENNReal.ofReal (n.phiGrad ^ 2)
  flux_le : periodLIntegral (fun σ y => matSq (p.flux σ y)) ≤ ENNReal.ofReal (n.flux ^ 2)

def RemainderBounded (R : ℝ → Space → Space) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ AEStronglyMeasurable (fun z : ℝ × Space => R z.1 z.2) volume ∧
    periodLIntegral (fun σ y => ‖y‖ ^ 2 * ‖R σ y‖ ^ 2) ≤ ENNReal.ofReal ((ρ / 2) ^ 2)

def axisRotation (α : ℝ) (y : Space) : Space :=
  (Real.cos α * y 0 - Real.sin α * y 1) • unitVector 0 + (Real.sin α * y 0 + Real.cos α * y 1) • unitVector 1
    + y 2 • unitVector 2

def complexComponent (c : Fin 3) (x : Space) : ℂ :=
  if c = 0 then (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
  else if c = 1 then (x 0 : ℂ) - (x 1 : ℂ) * Complex.I else (x 2 : ℂ)

def componentWeight (c : Fin 3) : ℝ := if c = 2 then 1 else 1 / 2

def AzimuthalBounded (R : ℝ → Space → Space) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ AEStronglyMeasurable (fun z : ℝ × Space => R z.1 z.2) volume ∧
    ∃ (N : ℕ) (amp : Fin N → Space → ℂ) (comp : Fin N → Fin 3) (freq order : Fin N → ℤ),
    Function.Injective (fun p : Fin N => (comp p, freq p, order p)) ∧
    (∀ p, AEStronglyMeasurable (amp p) volume) ∧
    (∀ p α y, amp p (axisRotation α y) = Complex.exp ((order p : ℂ) * (α : ℂ) * Complex.I) * amp p y) ∧
    (∀ σ, ∀ᵐ y, ∀ c, complexComponent c (R σ y) = ∑ p ∈ Finset.univ.filter (fun p => comp p = c),
      Complex.exp (2 * (Real.pi : ℂ) * (freq p : ℂ) * (σ : ℂ) * Complex.I) * amp p y) ∧
    (∑ p, ENNReal.ofReal (componentWeight (comp p) / (|(order p : ℝ)| + 1 / 2) ^ 2) *
      ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2 * ‖amp p y‖ ^ 2)) ≤ ENNReal.ofReal (ρ ^ 2)

def DualBounded (R : ℝ → Space → Space) (ρ : ℝ) : Prop :=
  ∃ (R₁ R₂ : ℝ → Space → Space) (ρ₁ ρ₂ : ℝ), (∀ σ y, R σ y = R₁ σ y + R₂ σ y) ∧
    AzimuthalBounded R₁ ρ₁ ∧ RemainderBounded R₂ ρ₂ ∧ ρ₁ + ρ₂ ≤ ρ

structure PinData (k : ℕ) where
  potential : Fin k → ℝ → Space → Space
  generator : Fin k → ℝ → Space → Space

structure AdjointDefectEntry (k : ℕ) where
  field : ℝ → Space → Space
  pinCoef : Fin k → ℝ
  pins : PinData k
  centre : (Fin k → ℝ) → ℝ → Space → Space
  centrePeriod : ℝ
  periodRate : Fin k → ℝ
  fittedSet : Finset (Fin k)
  fitted : Fin k → ℝ → Space → Space
  free : (Fin k → ℝ) → Fin k → ℝ → Space → Space
  centrePotential : PotentialData
  fittedPotential : Fin k → PotentialData
  centreNumbers : PotentialNumbers
  fittedNumbers : Fin k → PotentialNumbers
  coordBound : Fin k → ℝ
  freeWeight : Fin k → ℝ
  freeValue : ℝ
  freeDual : ℝ
  timeDual : ℝ
  pinError : ℝ
  pinRound : ℝ
  pinCoefNorm : ℝ

namespace AdjointDefectEntry

variable {k : ℕ} (r : AdjointDefectEntry k)

def pinFlux (σ : ℝ) (y : Space) : Space →L[ℝ] Space :=
  fderiv ℝ (r.field σ) y - ∑ l, r.pinCoef l • (fderiv ℝ (r.pins.generator l σ) y
    - ContinuousLinearMap.adjoint (fderiv ℝ (r.pins.generator l σ) y))

def centreResidual (q : Fin k → ℝ) : ℝ → Space → Space :=
  adjointTransport r.centrePeriod (r.centre q) r.field

def fittedResidual (i : Fin k) (σ : ℝ) (y : Space) : Space :=
  advectionShift (r.fitted i) r.field σ y - r.periodRate i • timeDerivative r.field σ y

def defectSum (w₀ : ℝ) : ℝ :=
  potentialDefect w₀ r.centreNumbers
    + (∑ i ∈ r.fittedSet, r.coordBound i * potentialDefect w₀ (r.fittedNumbers i))
    + (Real.sqrt (∑ i ∈ r.fittedSetᶜ, r.coordBound i ^ 2 / r.freeWeight i)
        * (r.freeValue + r.freeDual)
      + (∑ i ∈ r.fittedSetᶜ, |r.periodRate i| * r.coordBound i) * r.timeDual) / Real.sqrt w₀

def pinCharge (w₀ : ℝ) : ℝ :=
  r.pinError + r.pinCoefNorm * r.pinRound / Real.sqrt w₀

end AdjointDefectEntry

end AdjointDefect

end Breakdown

end
end

section

open scoped ContDiff ENNReal

open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace AdjointDefect

structure AdjointDefectBounded {k : ℕ} (d : ExtendedCertificateData k) (j : Fin k)
    (r : AdjointDefectEntry k) : Prop where
  coordBound_adjoint : ∀ i ∈ d.adjointSet, d.radius i ≤ r.coordBound i
  coordBound_stiff : ∀ i ∈ d.adjointSetᶜ, d.scale i ≠ 0 ∧ |d.stiffRadius| ≤ |d.scale i| * r.coordBound i
  centre_norms : PotentialNorms r.centrePotential r.centreNumbers
  centre_remainder : ∀ q ∈ d.params,
    DualBounded (remainderField d.weight (r.centreResidual q) r.pinFlux r.centrePotential) r.centreNumbers.remainder
  fitted_norms : ∀ i ∈ r.fittedSet, PotentialNorms (r.fittedPotential i) (r.fittedNumbers i)
  fitted_remainder : ∀ i ∈ r.fittedSet, DualBounded
    (remainderField d.weight (r.fittedResidual i) (fun _ _ => 0) (r.fittedPotential i))
    (r.fittedNumbers i).remainder
  freeWeight_pos : ∀ i ∈ r.fittedSetᶜ, 0 < r.freeWeight i
  freeValue_nonneg : 0 ≤ r.freeValue
  freeDual_nonneg : 0 ≤ r.freeDual
  free_value : ∀ q ∈ d.params, periodLIntegral (fun σ y =>
    (∑ i ∈ r.fittedSetᶜ, r.freeWeight i * ‖r.free q i σ y‖ ^ 2) * ‖r.field σ y‖ ^ 2) ≤
      ENNReal.ofReal (r.freeValue ^ 2)
  free_dual : ∃ δ : Fin k → ℝ, (∀ i ∈ r.fittedSetᶜ, ∀ q ∈ d.params,
    DualBounded (fun σ y => transposeApply (fderiv ℝ (r.free q i σ) y) (r.field σ y)) (δ i)) ∧
    ∑ i ∈ r.fittedSetᶜ, r.freeWeight i * δ i ^ 2 ≤ r.freeDual ^ 2
  time_dual : DualBounded (timeDerivative r.field) r.timeDual
  pinError_nonneg : 0 ≤ r.pinError
  pinRound_nonneg : 0 ≤ r.pinRound
  pin_error :
    periodLIntegral (fun σ y => ‖∑ l, r.pinCoef l • (r.pins.potential l σ y - r.pins.generator l σ y)‖ ^ 2) ≤
      ENNReal.ofReal (r.pinError ^ 2)
  pin_round : ∀ c : Fin k → ℝ,
    periodLIntegral (fun σ y => matSq (∑ l, c l • (d.pin l σ y - fderiv ℝ (r.pins.potential l σ) y))) ≤
      ENNReal.ofReal (r.pinRound ^ 2 * ∑ l, c l ^ 2)
  pinCoef_norm : Real.sqrt (∑ l, r.pinCoef l ^ 2) ≤ r.pinCoefNorm
  total : r.defectSum d.weight + r.pinCharge d.weight ≤ d.adjointDefect j

end AdjointDefect

end Breakdown

end
end

section

open scoped ContDiff ENNReal

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertReduction

def gapGradCoeff (w₀ : ℝ) (cubic : Bool) : ℝ :=
  if cubic then 2 / Real.sqrt 3 / Real.sqrt w₀ else supBoundFactor w₀

def shiftGradCoeff (w₀ : ℝ) (cubic : Bool) : ℝ :=
  if cubic then 2 / Real.sqrt 3 / (2 * Real.sqrt w₀) else supBoundFactor w₀

structure ModelFormNumbers where
  strainLower : ℝ
  gradCubic : ℝ

structure FrozenFormBounded {k : ℕ} (d : ExtendedCertificateData k) (r : ModelFormNumbers) : Prop where
  strainLower_nonneg : 0 ≤ r.strainLower
  gradCubic_nonneg : 0 ≤ r.gradCubic
  strain : ∀ q ∈ d.params, ∀ σ y (u : Space),
    -r.strainLower * ‖u‖ ^ 2 ≤ inner ℝ (fderiv ℝ (d.model q σ) y u) u
  grad_cubic : ∀ q ∈ d.params, ∀ σ,
    (∫⁻ y, ENNReal.ofReal (‖fderiv ℝ (d.model q σ) y‖ ^ 3)) ≤ ENNReal.ofReal (r.gradCubic ^ 3)
  sum_le : r.strainLower / d.weight + 2 / Real.sqrt 3 * r.gradCubic / (2 * Real.sqrt d.weight) ≤
    d.modelFormBound

structure AdjointQuadNumbers (k : ℕ) where
  cubicForm : Fin k → Bool
  sizeNum : Fin k → ℝ

def adjointQuadCoeff (w₀ : ℝ) (cubic : Bool) : ℝ :=
  if cubic then 2 / Real.sqrt 3 / w₀ else supBoundFactor w₀ / Real.sqrt w₀

def AdjointSizeBound (cubic : Bool) (ζ : Space → Space) (z : ℝ) : Prop :=
  if cubic then (∫⁻ y, ENNReal.ofReal (‖ζ y‖ ^ 3)) ≤ ENNReal.ofReal (z ^ 3)
  else (∫⁻ y, ENNReal.ofReal (‖ζ y‖ ^ 2)) ≤ ENNReal.ofReal (z ^ 2)

structure AdjointQuadraticBounded {k : ℕ} (d : ExtendedCertificateData k) (r : AdjointQuadNumbers k) :
    Prop where
  sizeNum_nonneg : ∀ j ∈ d.adjointSet, 0 ≤ r.sizeNum j
  size_bound : ∀ j ∈ d.adjointSet, ∀ q ∈ d.params, ∀ σ,
    AdjointSizeBound (r.cubicForm j) (d.adjoint j q σ) (r.sizeNum j)
  coeff_le : ∀ j ∈ d.adjointSet, adjointQuadCoeff d.weight (r.cubicForm j) * r.sizeNum j ≤ d.adjointQuad j

end CertReduction

end Breakdown

end
end

section

open scoped ContDiff ENNReal

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellReduction

namespace Instantiation

open CertCell CertCell.GivenShape

open CellCert.GivenFields (Spline cellCount cellIndex atFirst weightPoly heightRatio)

def movedParams (P : ShapeParams) (moving : ℝ → ℝ) (a : ℝ) : ShapeParams :=
  { P with radialPhase := fun s => P.radialPhase s + a * moving s }

def phaseRate {k : ℕ} (rate : Fin k → ℝ) (q : Fin k → ℝ) : ℝ := ∑ i, rate i * q i

def withOrigin (P : ShapeParams) (g : OriginProfile) : ShapeParams := { P with origin := g }

def affineField {k : ℕ} (P : ShapeParams) (g : OriginProfile) (centre : TimeFieldData)
    (gt : Fin k → OriginProfile) (tangent : Fin k → TimeFieldData) (q : Fin k → ℝ) : ℝ → Space → Space :=
  fun σ y => shapeInfoField (withOrigin P g) centre σ y + ∑ i, q i • shapeInfoField (withOrigin P (gt i)) (tangent i) σ y

def affineSecondDeriv {k : ℕ} (P : ShapeParams) (g : OriginProfile) (centre : TimeFieldData)
    (gt : Fin k → OriginProfile) (tangent : Fin k → TimeFieldData) (q : Fin k → ℝ) :
    ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space) :=
  fun σ y => shapeHess (withOrigin P g) centre σ y + ∑ i, q i • shapeHess (withOrigin P (gt i)) (tangent i) σ y

structure StepProfile where
  breaks : List ℝ
  piece : ℕ → Polynomial ℝ

def StepProfile.eval (S : StepProfile) (t : ℝ) : ℝ := (S.piece (cellIndex S.breaks t)).eval t

structure IsStepProfile (S : StepProfile) (edge : ℝ) : Prop where
  sorted : S.breaks.Pairwise (· < ·)
  first : S.breaks.head? = some 0
  last : S.breaks.getLast? = some 1
  joins : ∀ i, 1 ≤ i → i < cellCount S.breaks → ∀ o ≤ 2,
    (Polynomial.derivative^[o] (S.piece (i - 1))).eval (S.breaks.getD i 0) =
      (Polynomial.derivative^[o] (S.piece i)).eval (S.breaks.getD i 0)
  edge_mem : edge ∈ S.breaks
  edge_pos : 0 < edge
  edge_lt : edge < 1
  zero_below : ∀ i < cellCount S.breaks, S.breaks.getD (i + 1) 1 ≤ edge → S.piece i = 0
  one_above : ∃ t₁ < 1, ∀ t, t₁ ≤ t → t ≤ 1 → S.eval t = 1

def stepPhase (L : ℝ) (S : StepProfile) (s : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..Real.sqrt s, S.eval (r / (r + L)) / r

structure ProfileShapeEntry (k : ℕ) where
  params : ShapeParams
  step : StepProfile
  stepEdge : ℝ
  rate : Fin k → ℝ
  centre : TimeFieldData
  centreOrigin : OriginProfile
  tangent : Fin k → TimeFieldData
  tangentOrigin : Fin k → OriginProfile

namespace ProfileShapeEntry

variable {k : ℕ} (R : ProfileShapeEntry k)

def moving : ℝ → ℝ := stepPhase R.params.chartLength R.step

def matchRadius : ℝ := R.params.chartLength * R.stepEdge / (1 - R.stepEdge)

def paramsAt (q : Fin k → ℝ) : ShapeParams := movedParams R.params R.moving (phaseRate R.rate q)

def field (q : Fin k → ℝ) : ℝ → Space → Space :=
  affineField (R.paramsAt q) R.centreOrigin R.centre R.tangentOrigin R.tangent q

def secondDeriv (q : Fin k → ℝ) : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space) :=
  affineSecondDeriv (R.paramsAt q) R.centreOrigin R.centre R.tangentOrigin R.tangent q

end ProfileShapeEntry

structure IsProfileShapeEntry {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (R : ProfileShapeEntry k) : Prop where
  params_valid : IsShapeParams R.params
  step_valid : IsStepProfile R.step R.stepEdge
  centre_valid : IsTimeFieldData R.centre
  centreOrigin_valid : IsOriginProfile R.centreOrigin
  tangent_valid : ∀ i, IsTimeFieldData (R.tangent i)
  tangentOrigin_valid : ∀ i, IsOriginProfile (R.tangentOrigin i)
  azimuth_eq : R.params.azimuthOrder = D.azimuthOrder
  profile_eq : ∀ q, D.cert.profile q = R.field q
  profileSecondDeriv_eq : ∀ q, D.cert.profileSecondDeriv q = R.secondDeriv q
  target_eq : ∀ q i, D.cert.target q i = pinValue (D.cert.pin i) (fun σ y => fderiv ℝ (D.cert.profile q σ) y)

structure PressureKeyAmp where
  amp : Spline
  lowOrder : ℕ
  highOrder : ℕ
  axisOrder : ℕ

structure PressureFieldData where
  keys : Finset FieldKey
  amp : FieldKey → PressureKeyAmp

def pressureKeyValue (P : ShapeParams) (κ : FieldKey) (A : PressureKeyAmp) (σ : ℝ) (y : Space) : ℂ :=
  keyPhase P κ σ y * (weightPoly A.lowOrder A.highOrder (chartCoord P y) *
    (((1 - heightRatio y ^ 2) ^ A.axisOrder : ℝ) : ℂ) * A.amp.evalHalf (chartCoord P y) (heightRatio y))

def shapePressure (P : ShapeParams) (D : PressureFieldData) (σ : ℝ) (y : Space) : ℝ :=
  (∑ κ ∈ D.keys, pressureKeyValue P κ (D.amp κ) σ y).re

structure IsPressureFieldData (D : PressureFieldData) : Prop where
  keys_neg : ∀ κ, κ ∈ D.keys ↔ κ.negKey ∈ D.keys
  keys_flip : ∀ κ, κ ∈ D.keys ↔ κ.flipKey ∈ D.keys
  neg_amp : ∀ κ ∈ D.keys, SplineAgrees (D.amp κ.negKey).amp (D.amp κ).amp.conj
  flip_amp : ∀ κ ∈ D.keys, SplineAgrees (D.amp κ.flipKey).amp (reflectSpline false (D.amp κ).amp)
  neg_orders : ∀ κ ∈ D.keys, (D.amp κ.negKey).lowOrder = (D.amp κ).lowOrder ∧
    (D.amp κ.negKey).highOrder = (D.amp κ).highOrder ∧ (D.amp κ.negKey).axisOrder = (D.amp κ).axisOrder
  flip_orders : ∀ κ ∈ D.keys, (D.amp κ.flipKey).lowOrder = (D.amp κ).lowOrder ∧
    (D.amp κ.flipKey).highOrder = (D.amp κ).highOrder ∧ (D.amp κ.flipKey).axisOrder = (D.amp κ).axisOrder
  amp_class : ∀ κ ∈ D.keys, IsJoinedSpline 0 0 (D.amp κ).amp
  highOrder_ge : ∀ κ ∈ D.keys, 2 ≤ (D.amp κ).highOrder
  typeOne_axis : ∀ κ ∈ D.keys, κ.label.1 ≠ 0 → 1 ≤ (D.amp κ).axisOrder
  typeOne_origin : ∀ κ ∈ D.keys, κ.label.1 ≠ 0 → 1 ≤ (D.amp κ).lowOrder ∨
    ∀ j < cellCount (D.amp κ).amp.mesh.xBreaks, atFirst 0 ((D.amp κ).amp.piece 0 j) = 0
  typeTwo_axis : ∀ κ ∈ D.keys, κ.label.1 = 0 → (D.amp κ).axisOrder = 0
  typeTwo_origin : ∀ κ ∈ D.keys, κ.label.1 = 0 → (D.amp κ).lowOrder = 0 →
    ∃ c : ℂ, ∀ j < cellCount (D.amp κ).amp.mesh.xBreaks, atFirst 0 ((D.amp κ).amp.piece 0 j) = MvPolynomial.C c

structure PressureShapeEntry (k : ℕ) where
  centre : PressureFieldData
  tangent : Fin k → PressureFieldData

def PressureShapeEntry.pressure {k : ℕ} (Pr : PressureShapeEntry k) (R : ProfileShapeEntry k)
    (q : Fin k → ℝ) (σ : ℝ) (y : Space) : ℝ :=
  shapePressure (R.paramsAt q) Pr.centre σ y + ∑ i, q i * shapePressure (R.paramsAt q) (Pr.tangent i) σ y

structure IsPressureShapeEntry {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (R : ProfileShapeEntry k) (Pr : PressureShapeEntry k) : Prop where
  centre_valid : IsPressureFieldData Pr.centre
  tangent_valid : ∀ i, IsPressureFieldData (Pr.tangent i)
  pressureGrad_eq : ∀ q σ y, D.cert.pressureGrad q σ y =
    gradient (fun y' => Pr.pressure R q σ y' - ‖D.cert.profile q σ y'‖ ^ 2 / 2) y

structure AdjointShapeEntry (k : ℕ) where
  params : ShapeParams
  field : Fin k → TimeFieldData

structure IsAdjointShapeEntry {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (Z : AdjointShapeEntry k) : Prop where
  params_valid : IsShapeParams Z.params
  azimuth_eq : Z.params.azimuthOrder = D.azimuthOrder
  field_valid : ∀ j ∈ D.cert.adjointSet, IsTimeFieldData (Z.field j)
  highOrder_ge : ∀ j ∈ D.cert.adjointSet, ∀ κ ∈ (Z.field j).keys, 3 ≤ ((Z.field j).amp κ).highOrder
  adjoint_eq : ∀ j ∈ D.cert.adjointSet, ∀ q, D.cert.adjoint j q = shapeInfoField Z.params (Z.field j)

def InstantiationBounded {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (R : ProfileShapeEntry k) (Pr : PressureShapeEntry k) (Z : AdjointShapeEntry k) : Prop :=
  IsProfileShapeEntry D R ∧ IsPressureShapeEntry D R Pr ∧ IsAdjointShapeEntry D Z

def ballPairing (r : ℝ) (F M : ℝ → Space → Space) : ℝ :=
  ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y in Metric.closedBall (0 : Space) r, inner ℝ (F σ y) (M σ y)

def timeDeriv (W : ℝ → Space → Space) (σ : ℝ) (y : Space) : Space := deriv (fun s => W s y) σ

def centreDefect {k : ℕ} (freq : ℝ) (lam : Fin k → ℝ) (b : Fin k → ℝ → Space → Space)
    (W : ℝ → Space → Space) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (p : ℝ → Space → ℝ)
    (σ : ℝ) (y : Space) : Space :=
  freq • timeDeriv W σ y + (1 / 2 : ℝ) • W σ y + (1 / 2 : ℝ) • fderiv ℝ (W σ) y y - secondDerivTrace (H σ y)
    + advectionAt (W σ) y + (∑ l, lam l • b l σ y) + gradient (p σ) y
    - gradient (fun y' => ‖W σ y'‖ ^ 2 / 2) y

def linearDefect {k : ℕ} (freq freqi : ℝ) (lam : Fin k → ℝ) (b : Fin k → ℝ → Space → Space)
    (W Wi : ℝ → Space → Space) (Hi : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (pt : ℝ → Space → ℝ)
    (σ : ℝ) (y : Space) : Space :=
  freq • timeDeriv Wi σ y + freqi • timeDeriv W σ y + (1 / 2 : ℝ) • Wi σ y + (1 / 2 : ℝ) • fderiv ℝ (Wi σ) y y
    - secondDerivTrace (Hi σ y) + fderiv ℝ (W σ) y (Wi σ y) + fderiv ℝ (Wi σ) y (W σ y)
    + (∑ l, lam l • b l σ y) + gradient (pt σ) y - gradient (fun y' => inner ℝ (W σ y') (Wi σ y')) y

def quadraticDefect (freqi : ℝ) (Wi Wl : ℝ → Space → Space) (σ : ℝ) (y : Space) : Space :=
  freqi • timeDeriv Wl σ y + fderiv ℝ (Wl σ) y (Wi σ y) - gradient (fun y' => inner ℝ (Wi σ y') (Wl σ y') / 2) y

structure OffsetExpansionEntry (k : ℕ) where
  freqCentre : ℝ
  freqTangent : Fin k → ℝ
  multCentre : Fin k → ℝ
  multTangent : Fin k → Fin k → ℝ
  offsetCentre : Fin k → ℝ
  offsetLinear : Fin k → Fin k → ℝ
  offsetQuad : Fin k → Fin k → Fin k → ℝ
  centreErr : Fin k → ℝ
  linearErr : Fin k → Fin k → ℝ
  quadErr : Fin k → Fin k → Fin k → ℝ
  farDefect : ℝ
  farAdjoint : Fin k → ℝ

namespace OffsetExpansionEntry

variable {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : ProfileShapeEntry k)
  (Pr : PressureShapeEntry k) (O : OffsetExpansionEntry k)

def centreCoefficient : ℝ → Space → Space :=
  centreDefect O.freqCentre O.multCentre D.cert.actuator (shapeInfoField (withOrigin R.params R.centreOrigin) R.centre)
    (shapeHess (withOrigin R.params R.centreOrigin) R.centre) (shapePressure R.params Pr.centre)

def linearCoefficient (i : Fin k) : ℝ → Space → Space :=
  linearDefect O.freqCentre (O.freqTangent i) (O.multTangent i) D.cert.actuator
    (shapeInfoField (withOrigin R.params R.centreOrigin) R.centre)
    (shapeInfoField (withOrigin R.params (R.tangentOrigin i)) (R.tangent i))
    (shapeHess (withOrigin R.params (R.tangentOrigin i)) (R.tangent i)) (shapePressure R.params (Pr.tangent i))

def orderedQuadratic (i l : Fin k) : ℝ → Space → Space :=
  quadraticDefect (O.freqTangent i) (shapeInfoField (withOrigin R.params (R.tangentOrigin i)) (R.tangent i))
    (shapeInfoField (withOrigin R.params (R.tangentOrigin l)) (R.tangent l))

def quadraticCoefficient (i l : Fin k) : ℝ → Space → Space :=
  if i = l then O.orderedQuadratic R i i else fun σ y => O.orderedQuadratic R i l σ y + O.orderedQuadratic R l i σ y

end OffsetExpansionEntry

def coordRadius {k : ℕ} (d : ExtendedCertificateData k) (i : Fin k) : ℝ :=
  if i ∈ d.adjointSet then d.radius i else |d.stiffRadius| / |d.scale i|

def offsetSum {k : ℕ} (d : ExtendedCertificateData k) (O : OffsetExpansionEntry k) (j : Fin k) : ℝ :=
  |O.offsetCentre j| + O.centreErr j
    + (∑ i, (|O.offsetLinear j i - (if i = j then d.scale j else 0)| + O.linearErr j i) * coordRadius d i)
    + (∑ i, ∑ l ∈ Finset.Ici i, (|O.offsetQuad j i l| + O.quadErr j i l) * coordRadius d i * coordRadius d l)
    + O.farDefect * O.farAdjoint j

structure IsOffsetExpansionEntry {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (R : ProfileShapeEntry k) (Pr : PressureShapeEntry k) (Z : AdjointShapeEntry k)
    (O : OffsetExpansionEntry k) : Prop where
  period_eq : ∀ q ∈ D.cert.params, 1 / D.cert.period q = O.freqCentre + ∑ i, q i * O.freqTangent i
  multiplier_eq : ∀ q ∈ D.cert.params, ∀ l, D.cert.multiplier q l = O.multCentre l + ∑ i, q i * O.multTangent i l
  centre_close : ∀ j ∈ D.cert.adjointSet, |O.offsetCentre j - ((∑ l, D.cert.frame l j * O.multCentre l)
    - ballPairing R.matchRadius (O.centreCoefficient D R Pr) (shapeInfoField Z.params (Z.field j)))| ≤ O.centreErr j
  linear_close : ∀ j ∈ D.cert.adjointSet, ∀ i, |O.offsetLinear j i - ((∑ l, D.cert.frame l j * O.multTangent i l)
    - ballPairing R.matchRadius (O.linearCoefficient D R Pr i) (shapeInfoField Z.params (Z.field j)))| ≤ O.linearErr j i
  quad_close : ∀ j ∈ D.cert.adjointSet, ∀ i l, i ≤ l → |O.offsetQuad j i l
    + ballPairing R.matchRadius (O.quadraticCoefficient R i l) (shapeInfoField Z.params (Z.field j))| ≤ O.quadErr j i l
  farDefect_nonneg : 0 ≤ O.farDefect
  farAdjoint_nonneg : ∀ j ∈ D.cert.adjointSet, 0 ≤ O.farAdjoint j
  far_defect : ∀ q ∈ D.cert.params, periodLIntegral (fun σ y => if R.matchRadius < ‖y‖ then ‖D.cert.defect q σ y‖ ^ 2 else 0)
    ≤ ENNReal.ofReal (O.farDefect ^ 2)
  far_adjoint : ∀ j ∈ D.cert.adjointSet, periodLIntegral
    (fun σ y => if R.matchRadius < ‖y‖ then ‖shapeInfoField Z.params (Z.field j) σ y‖ ^ 2 else 0)
      ≤ ENNReal.ofReal (O.farAdjoint j ^ 2)
  offset_eq : ∀ j ∈ D.cert.adjointSet, D.cert.adjointOffset j = offsetSum D.cert O j

def profileCentreAt {k : ℕ} (R : ProfileShapeEntry k) (q : Fin k → ℝ) : ℝ → Space → Space :=
  shapeInfoField (withOrigin (R.paramsAt q) R.centreOrigin) R.centre

def profileTangentAt {k : ℕ} (R : ProfileShapeEntry k) (q : Fin k → ℝ) (i : Fin k) : ℝ → Space → Space :=
  shapeInfoField (withOrigin (R.paramsAt q) (R.tangentOrigin i)) (R.tangent i)

structure AdjointEntryLinks {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (R : ProfileShapeEntry k) (Z : AdjointShapeEntry k) (O : OffsetExpansionEntry k)
    (r : Fin k → AdjointDefect.AdjointDefectEntry k) : Prop where
  field_eq : ∀ j ∈ D.cert.adjointSet, (r j).field = shapeInfoField Z.params (Z.field j)
  coupling_eq : ∀ j ∈ D.cert.adjointSet, ∀ q ∈ D.cert.params, ∀ l, D.cert.coupling q j l = (r j).pinCoef l
  fitted_empty : ∀ j ∈ D.cert.adjointSet, (r j).fittedSet = ∅
  centre_eq : ∀ j ∈ D.cert.adjointSet, (r j).centre = profileCentreAt R
  free_eq : ∀ j ∈ D.cert.adjointSet, ∀ q i, (r j).free q i = profileTangentAt R q i
  centrePeriod_eq : ∀ j ∈ D.cert.adjointSet, 1 / (r j).centrePeriod = O.freqCentre
  periodRate_eq : ∀ j ∈ D.cert.adjointSet, (r j).periodRate = O.freqTangent

end Instantiation

end CellReduction

end Breakdown

end
end

section

open MeasureTheory

noncomputable section

open Classical

namespace Breakdown

namespace CertCell

namespace KnotZero

def planeOf (y : Space) : ℝ × ℝ := (Real.sqrt (y 0 ^ 2 + y 1 ^ 2), y 2)

def zeroOn (N : Set (ℝ × ℝ)) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) :
    ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space) :=
  fun σ y => if planeOf y ∈ N then 0 else HW σ y

end KnotZero

end CertCell

end Breakdown

end
end

section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open CellCert.GivenFields (Spline)

def planeNorm (p : ℝ × ℝ) : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)

def sphereKnots (P : ShapeParams) (breaks : List ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ b ∈ breaks, planeNorm p = chartRadius P b}

def coneKnots (breaks : List ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ b ∈ breaks, p.2 = b * planeNorm p}

def splineKnots (P : ShapeParams) (S : Spline) : Set (ℝ × ℝ) :=
  sphereKnots P S.mesh.tBreaks ∪ coneKnots S.mesh.xBreaks

def keyKnots (P : ShapeParams) (A : KeyAmp) : Set (ℝ × ℝ) :=
  splineKnots P A.radial ∪ splineKnots P A.polar ∪ splineKnots P A.stream ∪ splineKnots P A.swirl

def shapeKnots (P : ShapeParams) (D : TimeFieldData) : Set (ℝ × ℝ) :=
  {p | p.2 = 0} ∪ {p | p.1 = 0} ∪ {0} ∪ sphereKnots P [P.origin.edge] ∪ ⋃ κ ∈ D.keys, keyKnots P (D.amp κ)

def mirrorKnots (P : ShapeParams) (D : TimeFieldData) : Set (ℝ × ℝ) :=
  {p | p ∈ shapeKnots P D ∨ (p.1, -p.2) ∈ shapeKnots P D}

def knotZeroHess (P : ShapeParams) (D : TimeFieldData) : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space) :=
  KnotZero.zeroOn (mirrorKnots P D) (shapeHess P D)

end GivenShape

end CertCell

end Breakdown

end
end

section

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open CellCert.GivenFields (Spline cellCount)

structure ScaledJetAxis where
  breaks : List ℝ
  depth : ℕ
  bubbleCount : ℕ
  scale : List ℝ
  bubbleConst : List ℝ

def symmetricJacobi (α j : ℕ) : Polynomial ℝ :=
  Polynomial.C ((2 : ℝ)⁻¹ ^ j) * ∑ i ∈ Finset.range (j + 1),
    Polynomial.C ((Nat.choose (j + α) i * Nat.choose (j + α) (j - i) : ℕ) : ℝ) *
      (Polynomial.X - 1) ^ (j - i) * (Polynomial.X + 1) ^ i

namespace ScaledJetAxis

def base (A : ScaledJetAxis) : JetAxis := ⟨A.breaks, A.depth, A.bubbleCount⟩

def convert (A : ScaledJetAxis) : JetDof → JetDof → ℂ
  | .node k p, .node k' p' => if k = k' ∧ p = p' then (((A.scale.getD k 1)⁻¹ ^ p : ℝ) : ℂ) else 0
  | .bubble i s, .bubble i' j =>
    if i = i' then
      ((A.bubbleConst.getD j 0 * (4 / (A.breaks.getD (i + 1) 0 - A.breaks.getD i 0) ^ 2) ^ A.depth *
        (2 / (A.breaks.getD (i + 1) 0 - A.breaks.getD i 0)) ^ s * (symmetricJacobi (2 * A.depth) j).coeff s : ℝ) : ℂ)
    else 0
  | _, _ => 0

end ScaledJetAxis

def HasSymmetricScale (A : ScaledJetAxis) : Prop := A.scale.length = A.breaks.length ∧ A.scale.reverse = A.scale

structure ScaledJetSpline where
  tAxis : ScaledJetAxis
  xAxis : ScaledJetAxis
  coef : JetDof → JetDof → ℂ

namespace ScaledJetSpline

def coefValues (H : ScaledJetSpline) : JetSpline := ⟨H.tAxis.base, H.xAxis.base, H.coef⟩

def toJet (H : ScaledJetSpline) : JetSpline :=
  ⟨H.tAxis.base, H.xAxis.base, fun d e => ∑ d' ∈ H.tAxis.base.dofs, ∑ e' ∈ H.xAxis.base.dofs,
    H.tAxis.convert d d' * H.xAxis.convert e e' * H.coef d' e'⟩

end ScaledJetSpline

structure ScaledKeyData where
  radial : ScaledJetSpline
  polar : ScaledJetSpline
  stream : ScaledJetSpline
  swirl : ScaledJetSpline
  axisCoef : ℂ
  lowOrder : ℕ
  highOrder : ℕ

namespace ScaledKeyData

def coefValueSets (K : ScaledKeyData) : JetKeyData :=
  ⟨K.radial.coefValues, K.polar.coefValues, K.stream.coefValues, K.swirl.coefValues, K.axisCoef, K.lowOrder,
    K.highOrder⟩

def toJets (K : ScaledKeyData) : JetKeyData :=
  ⟨K.radial.toJet, K.polar.toJet, K.stream.toJet, K.swirl.toJet, K.axisCoef, K.lowOrder, K.highOrder⟩

end ScaledKeyData

structure ScaledJetData where
  keys : Finset FieldKey
  data : FieldKey → ScaledKeyData

namespace ScaledJetData

def coefValueSets (S : ScaledJetData) : GivenJetData := ⟨S.keys, fun κ => (S.data κ).coefValueSets⟩

def toJets (S : ScaledJetData) : GivenJetData := ⟨S.keys, fun κ => (S.data κ).toJets⟩

end ScaledJetData

structure IsScaledJetData (S : ScaledJetData) : Prop where
  valueSets : IsGivenJetData S.coefValueSets
  typeTwo_scales : ∀ κ ∈ S.keys, κ.label.1 = 0 →
    HasSymmetricScale (S.data κ).stream.xAxis ∧ HasSymmetricScale (S.data κ).swirl.xAxis
  self_conj_flip_scales : ∀ κ ∈ S.keys, κ.label.1 ≠ 0 → κ.flipKey.negKey = κ →
    HasSymmetricScale (S.data κ).radial.xAxis ∧ HasSymmetricScale (S.data κ).polar.xAxis

structure IsScaledJetEntry {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (X : Instance.InstanceData k C nE nM) (F : GivenShapeEntry k) (S : ScaledJetData) : Prop where
  jets : IsScaledJetData S
  model_eq : F.model = S.toJets.model
  params_valid : IsShapeParams F.params
  actuatorParams_valid : ∀ i, IsShapeParams (F.actuatorParams i)
  actuators_valid : ∀ i, IsCompactTimeFieldData (F.actuatorEdge i) (F.actuators i)
  azimuth_eq : F.params.azimuthOrder = D.azimuthOrder
  actuatorAzimuth_eq : ∀ i, (F.actuatorParams i).azimuthOrder = D.azimuthOrder
  given_eq : D.given = shapeInfoField F.params F.model
  givenHess_eq : D.givenHess = knotZeroHess F.params F.model
  labels_cover : harmonicsOf D.azimuthOrder F.model ⊆ D.givenLabels
  labels_symm : ∀ β ∈ D.givenLabels, -β ∈ D.givenLabels
  actuator_eq : ∀ i, D.cert.actuator i = shapeInfoField (F.actuatorParams i) (F.actuators i)
  actuatorModes_eq : ∀ i, X.actuatorModes i = labelsOf (F.actuators i)

end GivenShape

end CertCell

end Breakdown

end
end

section

open scoped ContDiff ENNReal ComplexOrder

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CertCell

namespace Bridge

structure CreditPatch where
  label : ℤ × ℤ
  inner : ℝ
  outer : ℝ
  height : ℝ
  charge : ℝ × ℝ → ℝ
  chargeLower : ℝ
  chargeUpper : ℝ
  testCount : ℕ
  test : Fin testCount → ℝ × ℝ → ℝ
  testSlope : NNReal
  testForm : Matrix (Fin testCount) (Fin testCount) ℝ
  segmentCount : ℕ
  segment : Fin segmentCount → PlaneSegment
  dataCount : ℕ
  dataOf : Fin dataCount → (Σ s : Fin segmentCount, Fin (segment s).testCount)
  traceMap : Matrix (Fin testCount) (Fin dataCount) ℝ
  credit : Matrix (Fin dataCount) (Fin dataCount) ℂ

namespace CreditPatch

variable (R : CreditPatch)

def region : Set (ℝ × ℝ) := patch R.inner R.outer R.height

def testCombination (c : Fin R.testCount → ℂ) : ℝ × ℝ → ℂ :=
  fun p => ∑ i, (starRingEnd ℂ) (c i) * (R.test i p : ℂ)

def traceData (g : Fin R.dataCount → ℂ) : Fin R.testCount → ℂ :=
  fun i => ∑ d, (R.traceMap i d : ℂ) * g d

end CreditPatch

structure IsCreditPatch (R : CreditPatch) : Prop where
  inner_pos : 0 < R.inner
  inner_lt_outer : R.inner < R.outer
  height_pos : 0 < R.height
  charge_measurable : Measurable R.charge
  charge_lower_pos : 0 < R.chargeLower
  charge_between : ∀ p, R.chargeLower ≤ R.charge p ∧ R.charge p ≤ R.chargeUpper
  test_slope_bound : ∀ i, LipschitzWith R.testSlope (R.test i)
  test_sides : ∀ i z, R.test i (R.inner, z) = 0 ∧ R.test i (R.outer, z) = 0
  test_top : ∀ i r, R.test i (r, R.height) = 0
  segments : ∀ s, IsPlaneSegment (R.segment s)
  segments_cover : ∀ r, R.inner ≤ r → r ≤ R.outer →
    ∃ s, (R.segment s).lower ≤ r ∧ r ≤ (R.segment s).upper
  segments_disjoint : ∀ s s', s ≠ s' → (R.segment s).upper ≤ (R.segment s').lower ∨
    (R.segment s').upper ≤ (R.segment s).lower
  segments_inside : ∀ s, R.inner ≤ (R.segment s).lower ∧ (R.segment s).upper ≤ R.outer
  trace_expansion : ∀ i s r, (R.segment s).lower ≤ r → r ≤ (R.segment s).upper →
    r * R.test i (r, 0) = ∑ d, (if (R.dataOf d).1 = s then R.traceMap i d * (R.segment (R.dataOf d).1).test (R.dataOf d).2 r else 0)
  form_posDef : R.testForm.PosDef
  form_bound : ∀ c : Fin R.testCount → ℂ,
    ∫ p in patch R.inner R.outer R.height, patchGradSq R.label.2 (R.testCombination c) p / R.charge p * p.1
      ≤ Coupling.realQuadForm R.testForm c
  credit_le : ∀ g : Fin R.dataCount → ℂ,
    Coupling.quadForm R.credit g ≤ Coupling.realQuadForm R.testForm⁻¹ (R.traceData g)

end Bridge

end CertCell

end Breakdown

end
end

section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CertCell

namespace CellCalculus

open SteadyCert CellCert CellCert.CellAnalysis CellCert.CellFormula CellCert.CellEnergy

def gradAt (m : ℕ) (ι : ℤ × ℤ) (G : ℝ → Space → (Space →L[ℝ] Space)) (a b : Fin 3) (p : ℝ × ℝ) : ℂ :=
  labelGrad m ι G p (a, b)

def velAt (m : ℕ) (ι : ℤ × ℤ) (v : ℝ → Space → Space) (a : Fin 3) (p : ℝ × ℝ) : ℂ :=
  labelVel m ι v p a

def IsHarmonicLayout (m : ℕ) (K : CellBox) (B : CellBases) (modes : Finset ℤ) (L : CellLayout) : Prop :=
  ∃ (c : FracCellData 0 0) (S : CellScalars), c.order = m ∧ S.resolved = modes ∧ IsCellLayout c K S B L

structure CellModeLayouts where
  bases : CellBases
  layout : ℤ × ℤ → CellLayout
  param : (ι : ℤ × ℤ) → ParamData (layout ι).Datum
  selection : (ι : ℤ × ℤ) → Fin (param ι).relCount → (layout ι).RelIndex

structure IsCellModeLayouts (m : ℕ) (M : CellMesh) (K : Fin M.count) (A : CellModeLayouts) : Prop where
  skeleton_positive : ∀ ι ∈ M.resolved K, 1 ≤ M.skeletonDeg K ι
  layout_valid : ∀ ι ∈ M.resolved K, IsHarmonicLayout m (M.box K) A.bases {ι.1} (A.layout ι)
  layout_volumeDeg : ∀ ι ∈ M.resolved K, (A.layout ι).degCoef = M.volumeDeg K ι
  layout_skeletonDeg : ∀ ι ∈ M.resolved K, ((A.layout ι).degSide : ℤ) = M.skeletonDeg K ι
  param_valid : ∀ ι ∈ M.resolved K, IsCellParam (A.layout ι) (A.param ι) (A.selection ι)

def coefPairValue (A : ModeCoefficients) (s : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℂ) : ℝ :=
  A.curl * curlSq s + A.strain * sumSq s + A.velocity * vecSq v

structure LeafValues where
  hessFloor : ℤ × ℤ → ℝ
  curlHessFloor : ℤ × ℤ → ℝ
  localMatrix : ℤ × ℤ → ℝ × ℝ → Matrix (Fin 12) (Fin 12) ℂ
  curlAbsorb : ℤ × ℤ → ℝ
  strainAbsorb : ℤ × ℤ → ℝ
  velocityAbsorb : ℤ × ℤ → ℝ
  boxCurl : ℤ × ℤ → ℝ
  boxStrain : ℤ × ℤ → ℝ
  boxVelocity : ℤ × ℤ → ℝ
  boxPairCurl : ℤ × ℤ → ℝ
  boxPairStrain : ℤ × ℤ → ℝ
  boxPairVelocity : ℤ × ℤ → ℝ

namespace LeafValues

variable (T : LeafValues)

def boxPenalty (ι : ℤ × ℤ) (s : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℂ) : ℝ :=
  T.boxCurl ι * curlSq s + T.boxStrain ι * sumSq s + T.boxVelocity ι * vecSq v

def boxPairPenalty (ι : ℤ × ℤ) (s : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℂ) : ℝ :=
  T.boxPairCurl ι * curlSq s + T.boxPairStrain ι * sumSq s + T.boxPairVelocity ι * vecSq v

def absorbValue (ι : ℤ × ℤ) (s : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℂ) : ℝ :=
  T.curlAbsorb ι * curlSq s + T.strainAbsorb ι * sumSq s + T.velocityAbsorb ι * vecSq v

end LeafValues

structure IsLeafValues (K : CellBox) (resolved : Finset (ℤ × ℤ)) (coef : ℤ × ℤ → ℝ × ℝ → ModeCoefficients)
    (ch : ModeCharges) (T : LeafValues) : Prop where
  hessFloor_pos : ∀ ι ∈ resolved, 0 < T.hessFloor ι
  hessFloor_le : ∀ ι ∈ resolved, ∀ p ∈ K.rect, T.hessFloor ι ≤ (coef ι p).hess
  curlHessFloor_nonneg : ∀ ι ∈ resolved, 0 ≤ T.curlHessFloor ι
  curlHessFloor_le : ∀ ι ∈ resolved, ∀ p ∈ K.rect, T.curlHessFloor ι ≤ (coef ι p).curlHess
  matrix_hermitian : ∀ ι ∈ resolved, ∀ p ∈ K.rect, (T.localMatrix ι p).IsHermitian
  matrix_regular : ∀ ι ∈ resolved, (∀ i j, Measurable (fun p => T.localMatrix ι p i j)) ∧
    ∃ C : ℝ, ∀ p ∈ K.rect, ∀ i j, ‖T.localMatrix ι p i j‖ ≤ C
  matrix_le : ∀ ι ∈ resolved, ∀ p ∈ K.rect, ∀ (s : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℂ),
    sesqValue (T.localMatrix ι p) (pairVec s v) ≤ coefPairValue (coef ι p) s v - T.boxPenalty ι s v
  pointwise : ∀ ι ∈ resolved, ∀ p ∈ K.rect, p.1 ≠ 0 → ∀ (s : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℂ),
    0 ≤ CellScalars.rHat K p * (sesqValue (T.localMatrix ι p) (pairVec s v)
          - supremumLoss (ch.curl ι p) (ch.product ι p) (ch.gradient ι p) (ch.length ι p) s v
          - T.boxPairPenalty ι s v)
      + T.absorbValue ι s v
  charges_nonneg : ∀ ι ∈ resolved, ∀ p ∈ K.rect, 0 ≤ ch.product ι p ∧ 0 ≤ ch.gradient ι p ∧ 0 < ch.length ι p
  symmetric : ∀ ι ∈ resolved, T.hessFloor (-ι) = T.hessFloor ι ∧ T.curlHessFloor (-ι) = T.curlHessFloor ι ∧
    T.curlAbsorb (-ι) = T.curlAbsorb ι ∧ T.strainAbsorb (-ι) = T.strainAbsorb ι ∧
    T.velocityAbsorb (-ι) = T.velocityAbsorb ι

def ownSolid {count : ℕ} (box : Fin count → CellBox) (K : Fin count) : Set Space :=
  {y | y ∈ (box K).solid ∧ 0 < CellCert.CellAnalysis.cylRadius y ∧ ∀ L, L ≠ K → y ∉ (box L).solid}

structure IsSplitPart {β : Type*} [NormedAddCommGroup β] (solid : Set Space)
    (full model high long : ℝ → Space → β) (boundHigh boundLong bound : ℝ) : Prop where
  high_bound : ∀ σ, ∀ y ∈ solid, ‖high σ y‖ ≤ boundHigh
  long_bound : ∀ σ, ∀ y ∈ solid, ‖long σ y‖ ≤ boundLong
  rest_bound : ∀ σ, ∀ y ∈ solid, ‖full σ y - model σ y - high σ y - long σ y‖ ≤ bound

structure IsSplitPartAE {β : Type*} [NormedAddCommGroup β] (solid : Set Space)
    (full model high long : ℝ → Space → β) (boundHigh boundLong bound : ℝ) : Prop where
  high_bound : ∀ σ, ∀ y ∈ solid, ‖high σ y‖ ≤ boundHigh
  long_bound : ∀ σ, ∀ y ∈ solid, ‖long σ y‖ ≤ boundLong
  rest_bound : ∀ᵐ p : ℝ × ℝ, ∀ σ θ : ℝ, cylPoint p.1 θ p.2 ∈ solid →
    ‖full σ (cylPoint p.1 θ p.2) - model σ (cylPoint p.1 θ p.2) - high σ (cylPoint p.1 θ p.2)
      - long σ (cylPoint p.1 θ p.2)‖ ≤ bound

def IsVecOrthogonal (K : CellBox) (m : ℕ) (deg : ℕ) (f : ℝ → Space → Space) : Prop :=
  ∀ (ι : ℤ × ℤ) (a : Fin 3) (i j : ℕ), i ≤ deg → j ≤ deg →
    ∫ p in K.rect, velAt m ι f a p * ((p.1 : ℂ) ^ i * (p.2 : ℂ) ^ j) = 0

def IsMatOrthogonal (K : CellBox) (m : ℕ) (deg : ℕ) (f : ℝ → Space → (Space →L[ℝ] Space)) : Prop :=
  ∀ (ι : ℤ × ℤ) (a b : Fin 3) (i j : ℕ), i ≤ deg → j ≤ deg →
    ∫ p in K.rect, gradAt m ι f a b p * ((p.1 : ℂ) ^ i * (p.2 : ℂ) ^ j) = 0

def vorticityOf (W : ℝ → Space → Space) : ℝ → Space → Space :=
  fun σ y => curlVec (fderiv ℝ (W σ) y)

def strainOf (W : ℝ → Space → Space) : ℝ → Space → (Space →L[ℝ] Space) :=
  fun σ y => (1 / 2 : ℝ) • (fderiv ℝ (W σ) y + ContinuousLinearMap.adjoint (fderiv ℝ (W σ) y))

def vorticityGradOf (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) :
    ℝ → Space → (Space →L[ℝ] Space) :=
  fun σ y => CoerciveWeak.vortGradMap (HW σ y)

structure CellModelHigh where
  velocity : ℝ → Space → Space
  vorticity : ℝ → Space → Space
  strain : ℝ → Space → (Space →L[ℝ] Space)
  vorticityGrad : ℝ → Space → (Space →L[ℝ] Space)

structure CellModelLong where
  velocity : ℝ → Space → Space
  vorticity : ℝ → Space → Space
  strain : ℝ → Space → (Space →L[ℝ] Space)
  vorticityGrad : ℝ → Space → (Space →L[ℝ] Space)
  cut : ℕ
  errVelocity : ℝ
  errVorticity : ℝ
  errStrain : ℝ
  errVorticityGrad : ℝ

def CellModelLong.IsLowLabel (L : CellModelLong) (α : ℤ × ℤ) : Prop := |α.1| ≤ (L.cut : ℤ)

structure IsCellModelSplit {count : ℕ} (box : Fin count → CellBox) (m : ℕ) (K : Fin count) (deg : ℕ)
    (W : ℝ → Space → Space) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (model : ModelPolys count) (err : ModelErrors) (high : CellModelHigh) (long : CellModelLong) : Prop where
  velocity : IsSplitPart (ownSolid box K) W (model.velocity.field box m) high.velocity long.velocity
    err.velocityHigh long.errVelocity err.velocity
  vorticity : IsSplitPart (ownSolid box K) (vorticityOf W) (model.vorticity.field box m) high.vorticity long.vorticity
    err.vorticityHigh long.errVorticity err.vorticity
  strain : IsSplitPart (ownSolid box K) (strainOf W) (model.strain.field box m) high.strain long.strain
    err.strainHigh long.errStrain err.strain
  vorticityGrad : IsSplitPartAE (ownSolid box K) (vorticityGradOf HW) (model.vorticityGrad.field box m)
    high.vorticityGrad long.vorticityGrad err.vorticityGradHigh long.errVorticityGrad err.vorticityGrad
  long_modes : ∀ α : ℤ × ℤ, |α.1| ≤ 2 * (long.cut : ℤ) → ∀ p : ℝ × ℝ,
    (∀ a, labelVel m α long.velocity p a = 0) ∧ (∀ a, labelVel m α long.vorticity p a = 0) ∧
      (∀ a b, labelGrad m α long.strain p (a, b) = 0) ∧ (∀ a b, labelGrad m α long.vorticityGrad p (a, b) = 0)
  long_regular : ContinuousOn (fun z : ℝ × Space => long.velocity z.1 z.2)
      {z | 0 < CellCert.CellAnalysis.cylRadius z.2 ∧ CellCert.CellAnalysis.cylHeight z.2 ≠ 0} ∧
    ContinuousOn (fun z : ℝ × Space => long.vorticity z.1 z.2)
      {z | 0 < CellCert.CellAnalysis.cylRadius z.2 ∧ CellCert.CellAnalysis.cylHeight z.2 ≠ 0} ∧
    AEStronglyMeasurable (fun z : ℝ × Space => long.strain z.1 z.2) volume ∧
    AEStronglyMeasurable (fun z : ℝ × Space => long.vorticityGrad z.1 z.2) volume
  long_symmetric : ∀ σ y, ContinuousLinearMap.adjoint (long.strain σ y) = long.strain σ y
  long_nonneg : 0 ≤ long.errVelocity ∧ 0 ≤ long.errVorticity ∧ 0 ≤ long.errStrain ∧ 0 ≤ long.errVorticityGrad
  velocity_orthogonal : IsVecOrthogonal (box K) m (2 * deg + 1) high.velocity
  vorticity_orthogonal : IsVecOrthogonal (box K) m (2 * deg + 1) high.vorticity
  strain_orthogonal : IsMatOrthogonal (box K) m (2 * deg + 1) high.strain
  vorticityGrad_orthogonal : IsMatOrthogonal (box K) m (2 * deg + 1) high.vorticityGrad
  high_symmetric : ∀ σ y, ContinuousLinearMap.adjoint (high.strain σ y) = high.strain σ y
  high_measurable : AEStronglyMeasurable (fun z : ℝ × Space => high.velocity z.1 z.2) volume ∧
    AEStronglyMeasurable (fun z : ℝ × Space => high.vorticity z.1 z.2) volume ∧
    AEStronglyMeasurable (fun z : ℝ × Space => high.strain z.1 z.2) volume ∧
    AEStronglyMeasurable (fun z : ℝ × Space => high.vorticityGrad z.1 z.2) volume
  model_conj_closed : model.velocity.IsConjugateClosed box ∧ model.vorticity.IsConjugateClosed box ∧
    model.strain.IsConjugateClosed box ∧ model.vorticityGrad.IsConjugateClosed box
  errors_nonneg : 0 ≤ err.velocity ∧ 0 ≤ err.vorticity ∧ 0 ≤ err.strain ∧ 0 ≤ err.vorticityGrad ∧
    0 ≤ err.velocityHigh ∧ 0 ≤ err.vorticityHigh ∧ 0 ≤ err.strainHigh ∧ 0 ≤ err.vorticityGradHigh

def testValue (K : CellBox) (φ : Fin 3 → CellPoly) (p : ℝ × ℝ) : Fin 3 → ℂ := fun a => (φ a).eval K p

def turnVector (k : ℝ) (x : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![(k : ℂ) * Complex.I * x 0 - x 1, (k : ℂ) * Complex.I * x 1 + x 0, (k : ℂ) * Complex.I * x 2]

def testGrad (K : CellBox) (k : ℝ) (φ : Fin 3 → CellPoly) (p : ℝ × ℝ) : Fin 3 → Fin 3 → ℂ :=
  fun a b => if b = 0 then CellBox.radialDeriv (fun p => (φ a).eval K p) p
    else if b = 2 then CellBox.heightDeriv (fun p => (φ a).eval K p) p
    else turnVector k (testValue K φ p) a / (p.1 : ℂ)

def IsTestSolenoidal (K : CellBox) (k : ℝ) (φ : Fin 3 → CellPoly) : Prop :=
  ∀ p ∈ K.rect, CellBox.radialDeriv (fun p => (p.1 : ℂ) * (φ 0).eval K p) p
    + (k : ℂ) * Complex.I * (φ 1).eval K p + (p.1 : ℂ) * CellBox.heightDeriv (fun p => (φ 2).eval K p) p = 0

def IsAxisRegularTest (K : CellBox) (k : ℝ) (φ : Fin 3 → CellPoly) : Prop :=
  ∃ C : ℝ, ∀ p ∈ K.rect, ∀ a, ‖turnVector k (testValue K φ p) a‖ ≤ C * p.1

def sideTestMoment (S : FaceSegment) (f : ℝ × ℝ → ℂ) (d : ℕ) : ℂ :=
  S.moment false f (CellBox.radialDeriv f) (CellBox.heightDeriv f) d

def basisValue (B : CellBases) (j l : ℕ) (p : ℝ × ℝ) : ℂ := ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ)

def frameWeight (p : ℝ × ℝ) (b : Fin 3) : ℂ := if b = 0 then (p.1 : ℂ) else if b = 2 then (p.2 : ℂ) else 0

def ownStrainRow (L : CellLayout) (k : ℝ) (φ : Fin 3 → CellPoly) (a b : Fin 3) (j l : ℕ) : ℂ :=
  ∫ p in L.box.rect, (p.1 : ℂ) * basisValue L.bases j l p *
    ((starRingEnd ℂ) (testGrad L.box k φ p a b)
      + (1 / 2 : ℂ) * frameWeight p b * (starRingEnd ℂ) ((φ a).eval L.box p))

def ownVelocityRow (L : CellLayout) (freq : ℝ) (φ : Fin 3 → CellPoly) (a : Fin 3) (j l : ℕ) : ℂ :=
  ((freq : ℂ) * Complex.I + 1 / 2) *
    ∫ p in L.box.rect, (p.1 : ℂ) * basisValue L.bases j l p * (starRingEnd ℂ) ((φ a).eval L.box p)

def sideGradRow (L : CellLayout) (φ : Fin 3 → CellPoly) (s : Fin L.segCount) (a : Fin 3) (d : ℕ) : ℂ :=
  -edgeSign (L.segment s).level (L.segment s).other *
    (if (L.segment s).radial then ((L.segment s).level : ℂ) else 1) *
    (starRingEnd ℂ) (sideTestMoment (L.segment s) (fun p => (φ a).eval L.box p) d)

def sidePresRow (L : CellLayout) (φ : Fin 3 → CellPoly) (s : Fin L.presCount) (d : ℕ) : ℂ :=
  edgeSign (L.presSegment s).level (L.presSegment s).other *
    (if (L.presSegment s).radial then ((L.presSegment s).level : ℂ) else 1) *
    (starRingEnd ℂ) (sideTestMoment (L.presSegment s)
      (fun p => (φ (if (L.presSegment s).radial then 0 else 2)).eval L.box p) d)

def ownRowVector (L : CellLayout) (k freq : ℝ) (φ : Fin 3 → CellPoly) : L.Datum → ℂ :=
  Sum.elim (fun i => ownStrainRow L k φ i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2)
  (Sum.elim (fun i => ownVelocityRow L freq φ i.2.1 i.2.2.1 i.2.2.2)
  (Sum.elim (fun _ => 0)
  (Sum.elim (fun i => sideGradRow L φ i.2.1 i.2.2.1 i.2.2.2)
  (Sum.elim (fun i => sidePresRow L φ i.2.1 i.2.2)
  (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 0)))))))

def IsPressureSegmentation (L : CellLayout) : Prop :=
  (∀ s, ((L.presSegment s).radial ∧ ((L.presSegment s).level = L.box.r₁ ∨ (L.presSegment s).level = L.box.r₂)) ∨
      (¬ (L.presSegment s).radial ∧ ((L.presSegment s).level = L.box.z₁ ∨ (L.presSegment s).level = L.box.z₂))) ∧
  (∀ s s', s ≠ s' → (L.presSegment s).radial = (L.presSegment s').radial →
      (L.presSegment s).level = (L.presSegment s').level →
      (L.presSegment s).hi ≤ (L.presSegment s').lo ∨ (L.presSegment s').hi ≤ (L.presSegment s).lo) ∧
  (∀ u, L.box.z₁ ≤ u → u ≤ L.box.z₂ → ∀ lev, (lev = L.box.r₂ ∨ (lev = L.box.r₁ ∧ L.box.r₁ ≠ 0)) →
      ∃ s, (L.presSegment s).radial ∧ (L.presSegment s).level = lev ∧ (L.presSegment s).lo ≤ u ∧ u ≤ (L.presSegment s).hi) ∧
  (∀ u, L.box.r₁ ≤ u → u ≤ L.box.r₂ → ∀ lev, (lev = L.box.z₁ ∨ lev = L.box.z₂) →
      ∃ s, ¬ (L.presSegment s).radial ∧ (L.presSegment s).level = lev ∧ (L.presSegment s).lo ≤ u ∧
        u ≤ (L.presSegment s).hi) ∧
  (∀ s, (L.presSegment s).radial → L.box.z₁ ≤ (L.presSegment s).lo ∧ (L.presSegment s).hi ≤ L.box.z₂ ∧
      (L.presSegment s).other = L.box.r₁ + L.box.r₂ - (L.presSegment s).level) ∧
  (∀ s, ¬ (L.presSegment s).radial → L.box.r₁ ≤ (L.presSegment s).lo ∧ (L.presSegment s).hi ≤ L.box.r₂ ∧
      (L.presSegment s).other = L.box.z₁ + L.box.z₂ - (L.presSegment s).level) ∧
  (∀ s d d', d < L.degSide → d' < L.degSide →
    ∫ u in Set.Icc (L.presSegment s).lo (L.presSegment s).hi, (L.presSegment s).test d u * (L.presSegment s).test d' u =
      if d = d' then 1 else 0)

def IsTestOfShape (K : CellBox) (q : ℕ) (φ : Fin 3 → CellPoly) : Prop :=
  ∀ a : Fin 3, ∃ c : ℕ → ℕ → ℂ, ∀ p : ℝ × ℝ, (φ a).eval K p
    = ∑ i ∈ Finset.range ((if a = 2 then q - 1 else q) + 1), ∑ j ∈ Finset.range ((if a = 0 then q - 1 else q) + 1),
        c i j * (p.1 : ℂ) ^ i * (p.2 : ℂ) ^ j

def couplingStrainRow (K : CellBox) (B : CellBases) (Wα : ℝ × ℝ → Fin 3 → ℂ) (φ : Fin 3 → CellPoly)
    (a b : Fin 3) (j l : ℕ) : ℂ :=
  ∫ p in K.rect, (p.1 : ℂ) * basisValue B j l p *
    ∑ i : Fin 3, (alternatingSymbol i b a : ℂ) *
      ∑ j' : Fin 3, ∑ l' : Fin 3, (alternatingSymbol i j' l' : ℂ) * Wα p j' * (starRingEnd ℂ) ((φ l').eval K p)

def couplingVelocityRow (K : CellBox) (B : CellBases) (Ωα : ℝ × ℝ → Fin 3 → ℂ) (φ : Fin 3 → CellPoly)
    (a : Fin 3) (j l : ℕ) : ℂ :=
  ∫ p in K.rect, (p.1 : ℂ) * basisValue B j l p *
    ∑ j' : Fin 3, ∑ l' : Fin 3, (alternatingSymbol a j' l' : ℂ) * (starRingEnd ℂ) ((φ j').eval K p) * Ωα p l'

def couplingRowVector (L : CellLayout) (Wα Ωα : ℝ × ℝ → Fin 3 → ℂ) (φ : Fin 3 → CellPoly) : L.Datum → ℂ :=
  Sum.elim (fun i => couplingStrainRow L.box L.bases Wα φ i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2)
  (Sum.elim (fun i => couplingVelocityRow L.box L.bases Ωα φ i.2.1 i.2.2.1 i.2.2.2) (fun _ => 0))

def opBound (A : Fin 3 → Fin 3 → ℂ) (c : ℝ) : Prop :=
  ∀ u : Fin 3 → ℂ, (∑ a : Fin 3, ‖∑ b : Fin 3, A a b * u b‖ ^ 2) ≤ c ^ 2 * ∑ b : Fin 3, ‖u b‖ ^ 2

structure IsChargeBound (m : ℕ) (K : CellBox) (resolved : Finset (ℤ × ℤ)) (W : ℝ → Space → Space)
    (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (ch : ModeCharges) : Prop where
  strain : ∀ ι ∈ resolved, ∀ p ∈ K.rect, ∀ σ θ : ℝ, ∀ u : Space,
    inner ℝ (strainOf W σ (cylPoint p.1 θ p.2) u) u ≤ ch.curl ι p * ‖u‖ ^ 2
  mean_gradient : ∀ ι ∈ resolved, ∀ p ∈ K.rect,
    opBound (fun a b => labelGrad m (0, 0) (vorticityGradOf HW) p (a, b)) (ch.product ι p)
  wave_gradient : ∀ ι ∈ resolved, ∀ p ∈ K.rect, ∀ σ θ : ℝ, ∀ u : Space,
    ‖vorticityGradOf HW σ (cylPoint p.1 θ p.2) u
      - CellMatField.frameMap θ (fun a b => (labelGrad m (0, 0) (vorticityGradOf HW) p (a, b)).re) u‖
      ≤ ch.gradient ι p * ‖u‖

structure BoxConstants where
  sourceWeight : ℝ
  secondLength : ℝ
  strainSlack : ℝ
  rowWeight : ℤ × ℤ → ℝ
  orthWeight : ℝ

structure IsLeafBoxLink (m : ℕ) (K : CellBox) (resolved tested : Finset (ℤ × ℤ)) (err : ModelErrors)
    (bc : BoxConstants) (ch : ModeCharges) (T : LeafValues) : Prop where
  constants_pos : 0 < bc.sourceWeight ∧ 0 < bc.secondLength ∧ 0 ≤ bc.strainSlack ∧ 0 < bc.orthWeight ∧ ∀ ι, 0 ≤ bc.rowWeight ι
  box_curl : ∀ ι ∈ resolved, 2 * bc.sourceWeight * err.velocity ^ 2 ≤ T.boxCurl ι
  box_strain : ∀ ι ∈ resolved, bc.strainSlack ≤ T.boxStrain ι
  box_velocity : ∀ ι ∈ resolved, 2 * bc.sourceWeight * err.vorticity ^ 2
    + (if ι ∈ tested then bc.rowWeight ι * (2 * Real.pi * (labelTime ι : ℝ) * err.periodInverse) ^ 2 else 0)
    ≤ T.boxVelocity ι
  pair_curl : ∀ ι ∈ resolved, err.strain ≤ T.boxPairCurl ι
  pair_strain : ∀ ι ∈ resolved, ∀ p ∈ K.rect,
    3 / (2 * Real.sqrt 2) * err.vorticityGrad * bc.secondLength ≤ T.boxPairStrain ι
  pair_velocity : ∀ ι ∈ resolved, ∀ p ∈ K.rect,
    3 / (2 * Real.sqrt 2) * err.vorticityGrad / ch.length ι p ≤ T.boxPairVelocity ι

def IsPeriodModel {k : ℕ} (params : Set (Fin k → ℝ)) (period : (Fin k → ℝ) → ℝ) (x₁ ε₁ : ℝ) : Prop :=
  ∀ q ∈ params, |1 / period q - x₁| ≤ ε₁

def lowSlotForm (L : CellLayout) (A : ℝ × ℝ → Matrix (Fin 12) (Fin 12) ℂ) : Matrix L.Datum L.Datum ℂ :=
  formOfRows (slotRow (layoutIndex L))
    (fun σ σ' => if σ.1 = σ'.1 then ∫ p in L.box.rect, ((L.box.lineWeight p.1 * CellScalars.rHat L.box p : ℝ) : ℂ) *
      matrixSesq (A p) (pairVec (slotValue L.bases σ.2 p).1 (slotValue L.bases σ.2 p).2)
        (pairVec (slotValue L.bases σ'.2 p).1 (slotValue L.bases σ'.2 p).2) else 0)

def lowStrainOf (L : CellLayout) (u : L.Datum → ℂ) (n : L.modes) (a b : Fin 3) (p : ℝ × ℝ) : ℂ :=
  ∑ j : Fin (L.degCoef + 1), ∑ l : Fin (L.degCoef + 1),
    u (CellDatum.lowStrain n a b j l) * ((basisFn L.bases j l p : ℝ) : ℂ)

def lowVelocityOf (L : CellLayout) (u : L.Datum → ℂ) (n : L.modes) (a : Fin 3) (p : ℝ × ℝ) : ℂ :=
  ∑ j : Fin L.degCoef, ∑ l : Fin L.degCoef, u (CellDatum.lowVelocity n a j l) * ((basisFn L.bases j l p : ℝ) : ℂ)

abbrev CellVar (M : CellMesh) (K : Fin M.count) (A : CellModeLayouts) :=
  Σ ι : M.resolved K, (A.layout ι.1).Datum

abbrev CellIndex (M : CellMesh) (K : Fin M.count) (A : CellModeLayouts) (n k : ℕ) :=
  (CellVar M K A ⊕ Fin n) ⊕ (Fin k ⊕ Fin k)

section CellForm

variable {k : ℕ} {C : Type} {nE nM : ℕ}

end CellForm

def IsPlaneMatched (L L' : CellLayout) : Prop :=
  (∀ s, ¬ (L.segment s).radial → (L.segment s).level = 0 → ∃ s', ¬ (L'.segment s').radial ∧
    (L'.segment s').level = 0 ∧ (L'.segment s').lo = (L.segment s).lo ∧ (L'.segment s').hi = (L.segment s).hi ∧
    (L'.segment s').testCoef = (L.segment s).testCoef) ∧
  (∀ s, ¬ (L.presSegment s).radial → (L.presSegment s).level = 0 → ∃ s', ¬ (L'.presSegment s').radial ∧
    (L'.presSegment s').level = 0 ∧ (L'.presSegment s').lo = (L.presSegment s).lo ∧
    (L'.presSegment s').hi = (L.presSegment s).hi ∧ (L'.presSegment s').testCoef = (L.presSegment s).testCoef)

section Entry

variable {k : ℕ} {C : Type} {nE nM : ℕ}

structure CellCalculusEntry (D : CellLayerData k C nE nM) where
  layouts : Fin D.mesh.count → CellModeLayouts
  leaves : Fin D.mesh.count → LeafValues
  boxConstants : Fin D.mesh.count → BoxConstants
  high : Fin D.mesh.count → CellModelHigh
  long : Fin D.mesh.count → CellModelLong
  entryCharges : Fin D.mesh.count → ℤ × ℤ → TailBand.EntryCharges
  pairLabels : Finset (ℤ × ℤ)
  pairProfile : Fin D.mesh.count → Fin k ⊕ Fin k → ℤ × ℤ → ℝ × ℝ → Fin 3 → Fin 3 → ℂ
  portCount : Fin D.mesh.count → ℕ
  portKey : (K : Fin D.mesh.count) → Fin (portCount K) → ℕ
  cellForm : (K : Fin D.mesh.count) →
    Matrix (CellIndex D.mesh K (layouts K) (portCount K) k) (CellIndex D.mesh K (layouts K) (portCount K) k) ℂ
  pairSlackLabels : Fin D.mesh.count → Finset (ℤ × ℤ)
  pairSlackWeight : Fin D.mesh.count → ℤ × ℤ → ℝ
  kappaCost : Fin D.mesh.count → ℝ
  creditCount : ℕ
  creditPatch : Fin creditCount → Bridge.CreditPatch
  creditOwner : (j : Fin creditCount) → Fin (creditPatch j).dataCount → Fin D.mesh.count
  creditCoord : (j : Fin creditCount) → (d : Fin (creditPatch j).dataCount) →
    CellVar D.mesh (creditOwner j d) (layouts (creditOwner j d))

structure CellCalculusConditions (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) : Prop where
  axis_modes : ∀ K, (D.mesh.box K).IsAxis → ∀ ι ∈ D.mesh.resolved K, ι.1 = 0
  layouts_valid : ∀ K, IsCellModeLayouts D.azimuthOrder D.mesh K (R.layouts K)
  leaves_valid : ∀ K, ∀ q ∈ D.cert.params, IsLeafValues (D.mesh.box K) (D.mesh.resolved K)
    (fun ι p => ModeCoefficients.ofPieces (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn
      D.azimuthOrder ι p) (D.charges (some K)) (R.leaves K)
  charges_valid : ∀ K, IsChargeBound D.azimuthOrder (D.mesh.box K) (D.mesh.resolved K) D.given D.givenHess
    (D.charges (some K))
  box_link : ∀ K, IsLeafBoxLink D.azimuthOrder (D.mesh.box K) (D.mesh.resolved K) (D.mesh.tested K)
    (D.modelErrors K) (R.boxConstants K) (D.charges (some K)) (R.leaves K)
  model_split : ∀ K, IsCellModelSplit D.mesh.box D.azimuthOrder K (D.mesh.maxVolumeDeg K) D.given D.givenHess
    D.model (D.modelErrors K) (R.high K) (R.long K)
  period_model : ∀ K, IsPeriodModel D.cert.params D.cert.period D.model.periodInverse
    (D.modelErrors K).periodInverse
  pair_profile_regular : ∀ K g ι, (∀ a b, AEStronglyMeasurable (fun p => R.pairProfile K g ι p a b)
      (volume.restrict (D.mesh.box K).rect)) ∧ ∃ C : ℝ, ∀ p ∈ (D.mesh.box K).rect, ∀ a b, ‖R.pairProfile K g ι p a b‖ ≤ C
  pressure_placed : ∀ K, ∀ ι ∈ D.mesh.resolved K, IsPressureSegmentation ((R.layouts K).layout ι) ∧
    ∀ s, (((R.layouts K).layout ι).presSegment s).radial → (((R.layouts K).layout ι).presSegment s).level ≠ 0
  gauge_placed : ∀ K, ∀ ι ∈ D.mesh.resolved K, ((R.layouts K).layout ι).gauge.radial →
    ((R.layouts K).layout ι).gauge.level ≠ 0 ∧
      0 ≤ min ((R.layouts K).layout ι).gauge.level ((R.layouts K).layout ι).gauge.other
  plane_matched : ∀ K, ∀ ι ∈ D.mesh.resolved K, labelFlip ι ∈ D.mesh.resolved K →
    IsPlaneMatched ((R.layouts K).layout ι) ((R.layouts K).layout (labelFlip ι))

end Entry

section Assembly

variable {k : ℕ} {C : Type} {nE nM : ℕ}

def modeBlockForm (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (K : Fin D.mesh.count)
    (ι : D.mesh.resolved K) : Matrix ((R.layouts K).layout ι.1).Datum ((R.layouts K).layout ι.1).Datum ℂ :=
  energyForm (D.mesh.box K) (R.layouts K).bases (layoutIndex ((R.layouts K).layout ι.1)) D.azimuthOrder
      (fun _ => (R.leaves K).hessFloor ι.1) (fun _ => (R.leaves K).curlHessFloor ι.1) (fun _ => 0)
    + lowSlotForm ((R.layouts K).layout ι.1) ((R.leaves K).localMatrix ι.1)

def energyLeafForm (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (K : Fin D.mesh.count) :
    Matrix (CellIndex D.mesh K (R.layouts K) (R.portCount K) k) (CellIndex D.mesh K (R.layouts K) (R.portCount K) k) ℂ :=
  Matrix.fromBlocks (Matrix.fromBlocks (Matrix.blockDiagonal' (modeBlockForm D R K)) 0 0 0) 0 0 0

end Assembly

end CellCalculus

end CertCell

end Breakdown

end
end

section

open MeasureTheory Matrix

open scoped ENNReal ComplexOrder

noncomputable section

namespace Breakdown

namespace CertCell

namespace CreditEval

open CellCert.CellAnalysis CellCert.CellFormula CellCalculus

variable {k : ℕ} {C : Type} {nE nM : ℕ}

def IsPlaneSideDatum (L : CellLayout) (S : Bridge.PlaneSegment) (j : Fin S.testCount) (x : L.Datum) (n : ℤ) : Prop :=
  ∃ (m : L.modes) (s : Fin L.segCount) (e : Fin (L.degSide + 2)),
    (m : ℤ) = n ∧ x = CellDatum.sideVelocity m s 2 e ∧ ¬ (L.segment s).radial ∧ (L.segment s).level = 0 ∧
    0 < (L.segment s).other ∧ (L.segment s).lo = S.lower ∧ (L.segment s).hi = S.upper ∧
    ∀ r, (L.segment s).test (e : ℕ) r = S.test j r

structure CreditEvalConditions (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) : Prop where
  mode_label : ∀ j d, labelHarmonic D.azimuthOrder (R.creditCoord j d).1.1 = (R.creditPatch j).label
  side_datum : ∀ j d, IsPlaneSideDatum ((R.layouts (R.creditOwner j d)).layout (R.creditCoord j d).1.1)
    ((R.creditPatch j).segment ((R.creditPatch j).dataOf d).1) ((R.creditPatch j).dataOf d).2
    (R.creditCoord j d).2 (R.creditCoord j d).1.1.1
  patches_valid : ∀ j, Bridge.IsCreditPatch (R.creditPatch j)
  region_in_mesh : ∀ j, (R.creditPatch j).region ⊆ ⋃ K, (D.mesh.box K).rect
  layouts_valid : ∀ K, IsCellModeLayouts D.azimuthOrder D.mesh K (R.layouts K)

end CreditEval

end CertCell

end Breakdown

end
end

section

open scoped ENNReal ComplexOrder

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace InstancePair

open Instance

structure IsPairSurrogate {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (R : CellCalculus.CellCalculusEntry D) (S : Fin k → Finset (ℤ × ℤ)) (ePair : Fin D.mesh.count → ℝ) : Prop where
  actuator_labels : ∀ i, ∀ ι ∈ S i, ι ∈ R.pairLabels ∧ -ι ∈ R.pairLabels
  pin_labels : ∀ i K, ∀ ι ∈ (D.pinValues i).labels K, ι ∈ R.pairLabels ∧ -ι ∈ R.pairLabels
  pin_profile : ∀ K i ι, ∀ p ∈ (D.mesh.box K).rect, ∀ a b,
    R.pairProfile K (.inr i) ι p a b = CellCalculus.gradAt D.azimuthOrder ι (D.cert.pin i) a b p
  exact_off_slack : ∀ K i, ∀ ι ∈ R.pairLabels, ι ∉ R.pairSlackLabels K → ∀ p ∈ (D.mesh.box K).rect, ∀ a b,
    R.pairProfile K (.inl i) ι p a b = CellCalculus.gradAt D.azimuthOrder ι (gradField (D.cert.actuator i)) a b p
  profile_regular : ∀ K g ι a b, AEStronglyMeasurable (fun p => R.pairProfile K g ι p a b) (volume.restrict (D.mesh.box K).rect) ∧
    ∃ c : ℝ, ∀ p ∈ (D.mesh.box K).rect, ‖R.pairProfile K g ι p a b‖ ≤ c
  slack_in_labels : ∀ K, R.pairSlackLabels K ⊆ R.pairLabels
  slack_weight_pos : ∀ K, ∀ ι ∈ R.pairSlackLabels K, 0 < R.pairSlackWeight K ι
  surrogate_error : ∀ K, ∑ ι ∈ R.pairSlackLabels K, (4 * R.pairSlackWeight K ι)⁻¹ * ∑ i,
      ∫ p in (D.mesh.box K).rect, p.1 * ∑ a : Fin 3, ∑ b : Fin 3,
        ‖R.pairProfile K (.inl i) ι p a b
          - CellCalculus.gradAt D.azimuthOrder ι (gradField (D.cert.actuator i)) a b p‖ ^ 2
    ≤ ePair K

end InstancePair

end CertCell

end Breakdown

end
end

section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

def HasEdgeBreak (tb : ℝ) (D : TimeFieldData) : Prop :=
  ∀ κ ∈ D.keys, (κ.label.1 ≠ 0 → tb ∈ (D.amp κ).radial.mesh.tBreaks ∧ tb ∈ (D.amp κ).polar.mesh.tBreaks) ∧
    (κ.label.1 = 0 → tb ∈ (D.amp κ).stream.mesh.tBreaks ∧ tb ∈ (D.amp κ).swirl.mesh.tBreaks)

structure ActuatorSupportFacts {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (F : GivenShapeEntry k) (H : ℝ) : Prop where
  actuator_eq : ∀ i, D.cert.actuator i = shapeInfoField (F.actuatorParams i) (F.actuators i)
  actuatorParams_valid : ∀ i, IsShapeParams (F.actuatorParams i)
  actuators_valid : ∀ i, IsCompactTimeFieldData (F.actuatorEdge i) (F.actuators i)
  edge_break : ∀ i, HasEdgeBreak (F.actuatorEdge i) (F.actuators i)
  radius_le : ∀ i, (F.actuatorParams i).chartLength * F.actuatorEdge i / (1 - F.actuatorEdge i) ≤ H
  mesh_covers : ∀ p : ℝ × ℝ, p ∈ Set.Icc 0 H ×ˢ Set.Icc 0 H → ∃ K, p ∈ (D.mesh.box K).rect

end GivenShape

end CertCell

end Breakdown

end
end

section

noncomputable section

namespace Breakdown.CertCell.GaugeKey

open Breakdown.CellCert.CellCoordinates Breakdown.CellCert.CellFormula

open Breakdown.CellCert.CellCoordinates.MeshSkeletonInternal

structure GaugeKeyValues where
  count : ℕ
  classLabel : Fin count → ℤ × ℤ
  conjClass : Fin count → Fin count
  deletedKey : Fin count → (ℤ × ℤ) × SkeletonKey
  endClass : ℤ × ℤ → SkeletonKey → Bool → Option (Fin count)
  incidence : Matrix (Fin count) (Fin count) ℤ
  incidenceInv : Matrix (Fin count) (Fin count) ℚ

namespace GaugeKeyValues

variable (G : GaugeKeyValues)

def endWeight (c : Fin G.count) (ι : ℤ × ℤ) (key : SkeletonKey) (b : Bool) : ℝ :=
  if G.endClass ι key b = some c then 1 else 0

def dirReal (c : Fin G.count) (ι : ℤ × ℤ) (key : SkeletonKey) : ℝ :=
  match key with
  | SkeletonKey.pressure n rad lev lo hi t d =>
      if ι = G.classLabel c ∧ n = 0 then
        (if rad then G.endWeight c ι key false * ∫ z in lo..hi, (keySegment rad lev lo hi t).test d z
          else G.endWeight c ι key true * radialWeightIntegral ((keySegment rad lev lo hi t).test d) hi
            - G.endWeight c ι key false * radialWeightIntegral ((keySegment rad lev lo hi t).test d) lo)
      else 0
  | _ => 0

def dir (c : Fin G.count) (ι : ℤ × ℤ) (key : SkeletonKey) : ℂ := (G.dirReal c ι key : ℂ)

def keyWeight : SkeletonKey → ℝ
  | SkeletonKey.pressure _ rad lev lo hi t d =>
      if rad then ∫ z in lo..hi, (keySegment rad lev lo hi t).test d z
      else radialWeightIntegral ((keySegment rad lev lo hi t).test d) hi
  | _ => 0

def deletedWeight (e : Fin G.count) : ℝ := keyWeight (G.deletedKey e).2

def matrix : Matrix (Fin G.count) (Fin G.count) ℂ :=
  fun e c => G.dir c (G.deletedKey e).1 (G.deletedKey e).2

def weightedIncidence : Matrix (Fin G.count) (Fin G.count) ℂ :=
  fun e c => (G.deletedWeight e : ℂ) * (G.incidence e c : ℂ)

end GaugeKeyValues

end Breakdown.CertCell.GaugeKey

end
end

section

noncomputable section

namespace Breakdown.CertCell.GaugeKey

open Breakdown.CellCert.CellCoordinates

def keyMode : SkeletonKey → Option ℤ
  | SkeletonKey.velocity n _ _ _ _ _ _ _ => some n
  | SkeletonKey.gradient n _ _ _ _ _ _ _ => some n
  | SkeletonKey.pressure n _ _ _ _ _ _ => some n
  | SkeletonKey.corner n _ _ => some n
  | SkeletonKey.stream _ => some 0
  | SkeletonKey.private_ => none

open Classical in
def planeSign : SkeletonKey → Option ℝ
  | SkeletonKey.velocity _ rad lev _ _ _ a _ => if rad = false ∧ lev = 0 then some (frameSign a) else none
  | SkeletonKey.gradient _ rad lev _ _ _ a _ => if rad = false ∧ lev = 0 then some (-frameSign a) else none
  | SkeletonKey.pressure _ rad lev _ _ _ _ => if rad = false ∧ lev = 0 then some 1 else none
  | SkeletonKey.corner _ p a => if p.2 = 0 then some (frameSign a) else none
  | SkeletonKey.stream p => if p.2 = 0 then some (-1) else none
  | SkeletonKey.private_ => none

def RealLabelOmitted (ι : ℤ × ℤ) (key : SkeletonKey) (imag : Bool) : Prop :=
  ι = 0 ∧ keyMode key = some 0 ∧ imag = true

def PlanePairOmitted (ι : ℤ × ℤ) (key : SkeletonKey) (imag : Bool) : Prop :=
  ι.1 = 2 * ι.2 ∧ 1 ≤ ι.2 ∧ keyMode key = some ι.1 ∧
    ((planeSign key = some 1 ∧ imag = true) ∨ (planeSign key = some (-1) ∧ imag = false))

def PlaneOddOmitted (ι : ℤ × ℤ) (key : SkeletonKey) : Prop :=
  ι.1 = 0 ∧ keyMode key = some 0 ∧ planeSign key = some (-1)

namespace GaugeKeyValues

variable (G : GaugeKeyValues)

def DeletedOmitted (ι : ℤ × ℤ) (key : SkeletonKey) : Prop := ∃ e, G.deletedKey e = (ι, key)

structure Conditions : Prop where
  label_axis : ∀ c, (G.classLabel c).1 = 0
  conj_invol : ∀ c, G.conjClass (G.conjClass c) = c
  conj_label : ∀ c, G.classLabel (G.conjClass c) = -G.classLabel c
  conj_self : ∀ c, G.classLabel c = 0 → G.conjClass c = c
  deleted_label : ∀ e, (G.deletedKey e).1 = G.classLabel e
  deleted_conj : ∀ e, (G.deletedKey (G.conjClass e)).2 = (G.deletedKey e).2
  deleted_pressure : ∀ e, ∃ rad lev lo hi t d, (G.deletedKey e).2 = SkeletonKey.pressure 0 rad lev lo hi t d
  weight_ne : ∀ e, G.deletedWeight e ≠ 0
  matrix_eq : ∀ e c, G.matrix e c = G.weightedIncidence e c
  inv_left : ∀ c c', ∑ e, G.incidenceInv c e * (G.incidence e c' : ℚ) = if c = c' then 1 else 0
  inv_right : ∀ e e', ∑ c, (G.incidence e c : ℚ) * G.incidenceInv c e' = if e = e' then 1 else 0
  inv_conj : ∀ c e, G.incidenceInv (G.conjClass c) (G.conjClass e) = G.incidenceInv c e
  inv_block : ∀ c e, G.incidenceInv c e ≠ 0 → G.classLabel c = G.classLabel e

end GaugeKeyValues

end Breakdown.CertCell.GaugeKey

end
end

section

open scoped ENNReal

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace CellLayerData

variable {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)

def withFormCoercivity (c : ℝ) : CellLayerData k C nE nM :=
  { D with pieces := fun q => { D.pieces q with c := c } }

end CellLayerData

section Statements

variable {k : ℕ} {C : Type} {nE nM : ℕ}

structure AdmissibleTuple (D : CellLayerData k C nE nM) (cForm : ℝ) (q : Fin k → ℝ) where
  v : ℝ → Space → Space
  G : ℝ → Space → (Space →L[ℝ] Space)
  H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)
  g : ℝ → Space → Space
  κ : Fin k → ℝ
  F : ℝ → Space → Space
  perturbation : IsPerturbation D.cert.symmetries (D.cert.period q) v G H g
  right_measurable : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume
  right_periodic : IsTimePeriodic F
  right_finite : periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤
  right_side : IsRightSide (D.cert.model q) D.cert.actuator κ v G g F
  pos_finite : (D.withFormCoercivity cForm).formPos q v G H < ⊤

structure IsBoxUniform (D : CellLayerData k C nE nM) : Prop where
  model_eq : ∀ q ∈ D.cert.params, D.cert.model q = D.given
  classOf_eq : ∀ q ∈ D.cert.params, (D.pieces q).classOf = (D.pieces 0).classOf
  convD_eq : ∀ q ∈ D.cert.params, (D.pieces q).convD = (D.pieces 0).convD
  convZ_eq : ∀ q ∈ D.cert.params, (D.pieces q).convZ = (D.pieces 0).convZ
  eps_eq : ∀ q ∈ D.cert.params, ∀ β, { D.pieces q |>.epsP β with frame := 0 } = { D.pieces 0 |>.epsP β with frame := 0 }
  mu_eq : ∀ q ∈ D.cert.params, ∀ β, { D.pieces q |>.muP β with frame := 0 } = { D.pieces 0 |>.muP β with frame := 0 }
  c_eq : ∀ q ∈ D.cert.params, (D.pieces q).c = D.coercivity
  cμ_eq : ∀ q ∈ D.cert.params, (D.pieces q).cμ = (D.pieces 0).cμ
  bounds_eq : ∀ q ∈ D.cert.params, D.bounds q = D.bounds 0

def globalForm (D : CellLayerData k C nE nM) (e : ℝ) (κ ζ : Fin k → ℝ) : ℝ :=
  -(D.coercivity * D.cert.multiplierWeight ^ 2 / (4 * Real.pi) + e) * ∑ i, κ i ^ 2
    - ∑ i, ζ i ^ 2 / (4 * Real.pi * D.pinWeight)

def realLeafForm {n A : Type} [Fintype n] [Fintype A] (P : Matrix n A ℂ) (Ψ : Matrix n n ℂ) :
    Matrix A A ℝ :=
  fun i j => ((P.conjTranspose * Ψ * P) i j).re

structure TreeEntry (D : CellLayerData k C nE nM) (R : CellCalculus.CellCalculusEntry D) where
  Slaved : Type
  slavedFintype : Fintype Slaved
  Free : Type
  freeFintype : Fintype Free
  embed : (K : Fin D.mesh.count) →
    Matrix (CellCalculus.CellIndex D.mesh K (R.layouts K) (R.portCount K) k) (Slaved ⊕ Free) ℂ
  globalLeaf : Matrix (Slaved ⊕ Free) (Slaved ⊕ Free) ℝ
  evalCell : Slaved → Option (Σ K : Fin D.mesh.count, CellCalculus.CellVar D.mesh K (R.layouts K))
  evalKappa : Slaved → Option (Fin k)
  evalImag : Slaved → Bool
  freeMap : Matrix Slaved Free ℝ
  Node : Type
  nodeFintype : Fintype Node
  parent : Node → Option Node
  root : Node
  Part : Fin D.mesh.count → Type
  partFintype : (K : Fin D.mesh.count) → Fintype (Part K)
  partOf : (K : Fin D.mesh.count) → CellCalculus.CellIndex D.mesh K (R.layouts K) (R.portCount K) k → Part K
  pieceNode : (K : Fin D.mesh.count) → Part K → Part K → Node
  NullPair : Type
  nullPairFintype : Fintype NullPair
  nullPairForm : NullPair → Matrix (Slaved ⊕ Free) (Slaved ⊕ Free) ℝ
  nullPairNode : NullPair → Bool → Node
  globalNode : Node
  creditNode : Fin R.creditCount → Node
  pivots : Node → Finset (Slaved ⊕ Free)
  slack : Node → Slaved ⊕ Free → ℝ
  Column : Type
  columnFintype : Fintype Column
  columnNode : Column → Node
  column : Column → Slaved ⊕ Free → ℝ
  basePoint : (q : Fin k → ℝ) → AdmissibleTuple D D.coercivity q
  skelKey : Slaved → Option ((ℤ × ℤ) × CellCert.CellCoordinates.SkeletonKey)
  keyLayout : CellCert.CellFormula.CellLayout
  gauge : GaugeKey.GaugeKeyValues

def keySeg (rad : Bool) (lev lo hi : ℝ) (t : ℕ → ℕ → ℝ) : CellCert.CellFormula.FaceSegment := ⟨rad, lev, lev + 1, lo, hi, t⟩

namespace TreeEntry

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D} (T : TreeEntry D R)

abbrev Leaf := ((Option (Σ K : Fin D.mesh.count, T.Part K × T.Part K)) ⊕ (T.NullPair × Bool)) ⊕ Fin R.creditCount

instance leafFintype : Fintype T.Leaf :=
  haveI := T.partFintype
  haveI := T.nullPairFintype
  inferInstance

open Classical in
def pieceForm (K : Fin D.mesh.count) (j j' : T.Part K) :
    Matrix (CellCalculus.CellIndex D.mesh K (R.layouts K) (R.portCount K) k)
      (CellCalculus.CellIndex D.mesh K (R.layouts K) (R.portCount K) k) ℂ :=
  fun a b => if T.partOf K a = j ∧ T.partOf K b = j' then R.cellForm K a b else 0

def creditEmbed (j : Fin R.creditCount) : Matrix (Fin (R.creditPatch j).dataCount) (T.Slaved ⊕ T.Free) ℂ :=
  fun d => T.embed (R.creditOwner j d) (Sum.inl (Sum.inl (R.creditCoord j d)))

def leafForm : T.Leaf → Matrix (T.Slaved ⊕ T.Free) (T.Slaved ⊕ T.Free) ℝ
  | .inl (.inl none) => T.globalLeaf
  | .inl (.inl (some ⟨K, (j, j')⟩)) =>
      (haveI := T.slavedFintype; haveI := T.freeFintype; realLeafForm (T.embed K) (T.pieceForm K j j'))
  | .inl (.inr (p, true)) => T.nullPairForm p
  | .inl (.inr (p, false)) => -T.nullPairForm p
  | .inr j => (haveI := T.slavedFintype; haveI := T.freeFintype; 2 • realLeafForm (T.creditEmbed j) (R.creditPatch j).credit)

def leafNode : T.Leaf → T.Node
  | .inl (.inl none) => T.globalNode
  | .inl (.inl (some ⟨K, (j, j')⟩)) => T.pieceNode K j j'
  | .inl (.inr (p, b)) => T.nullPairNode p b
  | .inr j => T.creditNode j

def tree (front : T.Node → Matrix (T.Slaved ⊕ T.Free) (T.Slaved ⊕ T.Free) ℝ) :
    Certificate.SignedTree T.Slaved T.Free where
  Leaf := T.Leaf
  leafFintype := T.leafFintype
  Node := T.Node
  nodeFintype := T.nodeFintype
  Column := T.Column
  columnFintype := T.columnFintype
  leafForm := T.leafForm
  leafNode := T.leafNode
  parent := T.parent
  root := T.root
  front := front
  pivots := T.pivots
  slack := T.slack
  columnNode := T.columnNode
  column := T.column

def gaugeDir (K : Fin D.mesh.count) (c : Fin T.gauge.count) :
    CellCalculus.CellIndex D.mesh K (R.layouts K) (R.portCount K) k → ℂ :=
  Sum.elim (Sum.elim (fun d => T.gauge.dir c d.1.1 (CellCert.CellCoordinates.keyOf ((R.layouts K).layout d.1.1) d.2))
    (fun _ => 0)) (fun _ => 0)

end TreeEntry

structure TreeConditionsGiven (D : CellLayerData k C nE nM) (R : CellCalculus.CellCalculusEntry D)
    (T : TreeEntry D R) : Prop where
  root_parent : T.parent T.root = none
  only_root : ∀ ν, T.parent ν = none → ν = T.root
  piece_node_symm : ∀ K j j', T.pieceNode K j j' = T.pieceNode K j' j
  node_conditions_given : ∃ front : T.Node → Matrix (T.Slaved ⊕ T.Free) (T.Slaved ⊕ T.Free) ℝ,
    (∀ ν, (haveI := T.slavedFintype; haveI := T.freeFintype;
      Certificate.PassesNodeEnclosure (T.tree front) ν)) ∧
    (haveI := T.slavedFintype; haveI := T.freeFintype; Certificate.PassesPivotCount (T.tree front))

structure CoefficientEntry (C : Type) (nE nM : ℕ) where
  count : ℕ
  entry : Fin count → TailBand.SetPieceBounds C nE nM
  modes : Fin count → Set (ℤ × ℤ)
  region : Fin count → Set (ℝ × ℝ)
  floor : ℝ
  resolvedLow : ℕ → ℤ × ℤ → ModeCoefficients
  resolvedFloor : ℝ

structure CoefficientConditions (D : CellLayerData k C nE nM) (E : CoefficientEntry C nE nM) : Prop where
  valid : ∀ q ∈ D.cert.params, ∀ j,
    (E.entry j).IsValidOn (D.pieces q) (D.cert.period q) (D.bounds q) D.azimuthOrder (E.modes j) (E.region j)
  covers : ∀ ι : ℤ × ℤ, ∀ p ∈ halfPlane, (∀ K, p ∈ (D.mesh.box K).rect → ι ∉ D.mesh.resolved K ∧ ι ∉ D.mesh.band K) →
    ∃ j, ι ∈ E.modes j ∧ p ∈ E.region j
  floor_bound : ∀ q ∈ D.cert.params, ∀ j, ∀ p ∈ E.region j,
    -E.floor ≤ ((E.entry j).lowCoef (D.pieces q) (D.bounds q) D.cert.weightFn p).hess ∧
    -E.floor ≤ ((E.entry j).lowCoef (D.pieces q) (D.bounds q) D.cert.weightFn p).curlGrad ∧
    -E.floor ≤ ((E.entry j).lowCoef (D.pieces q) (D.bounds q) D.cert.weightFn p).curl ∧
    -E.floor ≤ ((E.entry j).lowCoef (D.pieces q) (D.bounds q) D.cert.weightFn p).grad ∧
    -E.floor ≤ (p.1 ^ 2 + p.2 ^ 2) * ((E.entry j).lowCoef (D.pieces q) (D.bounds q) D.cert.weightFn p).vel
  resolved_valid : ∀ q ∈ D.cert.params, ∀ K, ∀ ι ∈ D.mesh.resolved K ∪ D.mesh.band K, ∀ p ∈ (D.mesh.box K).rect,
    (E.resolvedLow K ι).hess ≤ (ModeCoefficients.ofPieces (D.pieces q) (D.cert.period q) (D.bounds q)
      D.cert.weightFn D.azimuthOrder ι p).hess ∧
    (E.resolvedLow K ι).curlHess ≤ (ModeCoefficients.ofPieces (D.pieces q) (D.cert.period q) (D.bounds q)
      D.cert.weightFn D.azimuthOrder ι p).curlHess ∧
    (E.resolvedLow K ι).curl ≤ (ModeCoefficients.ofPieces (D.pieces q) (D.cert.period q) (D.bounds q)
      D.cert.weightFn D.azimuthOrder ι p).curl ∧
    (E.resolvedLow K ι).strain ≤ (ModeCoefficients.ofPieces (D.pieces q) (D.cert.period q) (D.bounds q)
      D.cert.weightFn D.azimuthOrder ι p).strain ∧
    (E.resolvedLow K ι).velocity ≤ (ModeCoefficients.ofPieces (D.pieces q) (D.cert.period q) (D.bounds q)
      D.cert.weightFn D.azimuthOrder ι p).velocity
  resolved_floor : ∀ K, ∀ ι ∈ D.mesh.resolved K ∪ D.mesh.band K, ∀ p ∈ (D.mesh.box K).rect,
    -E.resolvedFloor ≤ (E.resolvedLow K ι).hess ∧ -E.resolvedFloor ≤ (E.resolvedLow K ι).curlHess ∧
    -E.resolvedFloor ≤ (E.resolvedLow K ι).curl ∧ -E.resolvedFloor ≤ (E.resolvedLow K ι).strain ∧
    -E.resolvedFloor ≤ (p.1 ^ 2 + p.2 ^ 2) * (E.resolvedLow K ι).velocity

structure ContinuumConditionsGiven (D : CellLayerData k C nE nM) (X : Instance.InstanceData k C nE nM) :
    Prop where
  enclosure_admissible : ∃ epsSup epsGradSup ratio : ℝ, ∀ q ∈ D.cert.params,
    InstanceSplit.EnclosureAdmissibleClauses (D.pieces q) (D.cert.period q) (D.bounds q) D.given D.givenHess
      epsSup epsGradSup ratio
  values_flip : ∀ q ∈ D.cert.params, InstanceSplit.ValuesFlipClauses (D.pieces q) (D.bounds q)
  coefficients : ∃ E : CoefficientEntry C nE nM, CoefficientConditions D E

structure CellHypothesis (D : CellLayerData k C nE nM) (X : Instance.InstanceData k C nE nM)
    (R : CellCalculus.CellCalculusEntry D) (T : TreeEntry D R) (e : ℝ) : Prop where
  instance_entry : Instance.IsInstanceEntry D X
  cell_conditions : CellCalculus.CellCalculusConditions D R
  tree_conditions : TreeConditionsGiven D R T
  pair_surrogate : ∃ ePair : Fin D.mesh.count → ℝ, InstancePair.IsPairSurrogate D R X.actuatorModes ePair ∧
    ∑ K, R.kappaCost K + ∑ K, ePair K ≤ e
  credit_evaluations : CreditEval.CreditEvalConditions D R
  kappaCost_nonneg : ∀ K, 0 ≤ R.kappaCost K
  continuum_conditions_given : ContinuumConditionsGiven D X
  bound_valueSets : ∃ B : GivenShape.BoundValuesEntry D, GivenShape.IsBoundValuesEntry D B
  given_shape : ∃ (F : GivenShape.GivenShapeEntry k) (S : GivenShape.ScaledJetData) (Hs : ℝ),
    GivenShape.IsScaledJetEntry D X F S ∧ GivenShape.ActuatorSupportFacts D F Hs
  rowWeightMax_eq : X.rowWeightMax = 400 * (1 + 2 ^ (-18 : ℤ))
  mesh_valid : IsCellMesh D.mesh
  azimuth_ge : 3 ≤ D.azimuthOrder
  box_uniform : IsBoxUniform D
  weightFn_eq : D.cert.weightFn = fun _ => 39 / 50
  coercivity_eq : D.coercivity = 3 / 50
  pinWeight_eq : D.pinWeight = 1000
  mode_class : Bridge.IsModeClass D.cert.symmetries D.azimuthOrder

end Statements

end CertCell

end Breakdown

end
end

section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CertCell

namespace GaugeKey

variable {k : ℕ} {C : Type} {nE nM : ℕ}

def unitMoment : CellCert.CellCoordinates.SkeletonKey → ℝ
  | CellCert.CellCoordinates.SkeletonKey.pressure _ rad lev lo hi t d =>
      if rad then ∫ z in lo..hi, (CellCert.CellCoordinates.MeshSkeletonInternal.keySegment rad lev lo hi t).test d z
      else CellCert.CellFormula.radialWeightIntegral
          ((CellCert.CellCoordinates.MeshSkeletonInternal.keySegment rad lev lo hi t).test d) hi
        - CellCert.CellFormula.radialWeightIntegral
          ((CellCert.CellCoordinates.MeshSkeletonInternal.keySegment rad lev lo hi t).test d) lo
  | _ => 0

def KeyInHalfPlane : CellCert.CellCoordinates.SkeletonKey → Prop
  | CellCert.CellCoordinates.SkeletonKey.velocity _ rad lev lo _ _ _ _ => if rad then 0 < lev else 0 ≤ lo
  | CellCert.CellCoordinates.SkeletonKey.gradient _ rad lev lo _ _ _ _ => if rad then 0 < lev else 0 ≤ lo
  | CellCert.CellCoordinates.SkeletonKey.pressure _ rad lev lo _ _ _ => if rad then 0 < lev else 0 ≤ lo
  | CellCert.CellCoordinates.SkeletonKey.corner _ p _ => 0 < p.1
  | CellCert.CellCoordinates.SkeletonKey.stream p => 0 ≤ p.1
  | CellCert.CellCoordinates.SkeletonKey.private_ => True

end GaugeKey

namespace TreeEntry

open CellCert.CellCoordinates

variable {k : ℕ} {C : Type} {nE nM : ℕ} {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
  (T : TreeEntry D R)

def KeyPartOmitted (ι : ℤ × ℤ) (key : SkeletonKey) (imag : Bool) : Prop :=
  GaugeKey.RealLabelOmitted ι key imag ∨ (GaugeKey.PlanePairOmitted ι key imag ∧ GaugeKey.KeyInHalfPlane key) ∨
    (GaugeKey.PlaneOddOmitted ι key ∧ GaugeKey.KeyInHalfPlane key) ∨ T.gauge.DeletedOmitted ι key

def varDir (c : Fin T.gauge.count) (a : T.Slaved) : ℂ :=
  match T.evalCell a, T.evalKappa a with
  | some ⟨K, d⟩, _ => T.gaugeDir K c (Sum.inl (Sum.inl d))
  | none, some _ => 0
  | none, none =>
      match T.skelKey a with
      | some (ι, key) => T.gauge.dir c ι key
      | none => 0

def varPartDir (c : Fin T.gauge.count) (a : T.Slaved) : ℂ :=
  if T.evalImag a then (T.varDir c a - T.varDir (T.gauge.conjClass c) a) / (2 * Complex.I)
  else (T.varDir c a + T.varDir (T.gauge.conjClass c) a) / 2

def GaugeRowTransport (rowVec : ∀ K : Fin D.mesh.count, CellCalculus.CellVar D.mesh K (R.layouts K) → T.Slaved → ℂ) :
    Prop :=
  haveI := T.slavedFintype
  ∀ K d c, ¬ T.gauge.DeletedOmitted d.1.1 (keyOf ((R.layouts K).layout d.1.1) d.2) →
    T.gaugeDir K c (Sum.inl (Sum.inl d)) = ∑ a, rowVec K d a * T.varPartDir c a

structure GaugeKeyConditions : Prop where
  values : T.gauge.Conditions
  kernel : ∀ K c, R.cellForm K *ᵥ T.gaugeDir K c = 0 ∧ (R.cellForm K)ᴴ *ᵥ T.gaugeDir K c = 0
  credit : ∀ j d c, T.gaugeDir (R.creditOwner j d) c (Sum.inl (Sum.inl (R.creditCoord j d))) = 0
  unit_cover : ∀ K (d : CellCalculus.CellVar D.mesh K (R.layouts K)),
    (∃ rad lev lo hi t dd, keyOf ((R.layouts K).layout d.1.1) d.2 = SkeletonKey.pressure 0 rad lev lo hi t dd) →
    ∑ c, T.gauge.dirReal c d.1.1 (keyOf ((R.layouts K).layout d.1.1) d.2) =
      GaugeKey.unitMoment (keyOf ((R.layouts K).layout d.1.1) d.2)

structure RealKeyConditions : Prop where
  var_key_mode : ∀ a ι key, T.skelKey a = some (ι, key) → T.evalCell a = none → T.evalKappa a = none →
    GaugeKey.keyMode key = some ι.1
  key_geometry : ∀ K (d : CellCalculus.CellVar D.mesh K (R.layouts K)),
    GaugeKey.KeyInHalfPlane (keyOf ((R.layouts K).layout d.1.1) d.2)

end TreeEntry

end CertCell

end Breakdown

end
end

section

open MeasureTheory Matrix

open scoped ENNReal ComplexOrder

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

open CellCert.CellAnalysis CellCert.CellFormula CellCalculus

section Residual

variable {k : ℕ} {C : Type} {nE nM : ℕ}

abbrev CellVars (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (K : Fin D.mesh.count) : Type :=
  CellIndex D.mesh K (R.layouts K) (R.portCount K) k

structure IsRegionChargeBound (m : ℕ) (Z : Set (ℝ × ℝ)) (W : ℝ → Space → Space)
    (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (ch : ModeCharges) : Prop where
  strain : ∀ ι, ∀ p ∈ Z, ∀ σ θ : ℝ, ∀ u : Space,
    inner ℝ (strainOf W σ (cylPoint p.1 θ p.2) u) u ≤ ch.curl ι p * ‖u‖ ^ 2
  mean_gradient : ∀ ι, ∀ p ∈ Z, opBound (fun a b => labelGrad m (0, 0) (vorticityGradOf HW) p (a, b)) (ch.product ι p)
  wave_gradient : ∀ ι, ∀ p ∈ Z, ∀ σ θ : ℝ, ∀ u : Space,
    ‖vorticityGradOf HW σ (cylPoint p.1 θ p.2) u
      - CellMatField.frameMap θ (fun a b => (labelGrad m (0, 0) (vorticityGradOf HW) p (a, b)).re) u‖
      ≤ ch.gradient ι p * ‖u‖
  length_common : ∀ ι ι', ∀ p ∈ Z, ch.length ι p = ch.length ι' p
  length_pos : ∀ ι, ∀ p ∈ Z, 0 < ch.length ι p
  charges_nonneg : ∀ ι, ∀ p ∈ Z, 0 ≤ ch.product ι p ∧ 0 ≤ ch.gradient ι p

structure CellBlocks (V : Type) where
  potentialKept : Matrix V V ℂ
  pairingKept : Matrix V V ℂ
  top : Matrix V V ℂ
  bandWeight : ℤ × ℤ → Fin 12 → ℝ
  potentialSource : ℤ × ℤ → V → ℝ × ℝ → Fin 12 → ℂ
  pairingSource : ℤ × ℤ → V → ℝ × ℝ → Fin 12 → ℂ
  rowCount : ℕ
  rowMap : Matrix (Fin rowCount) V ℂ
  rowBand : Fin rowCount → ℤ × ℤ → ℝ × ℝ → Fin 12 → ℂ
  rowWeight : Matrix (Fin rowCount) (Fin rowCount) ℂ
  leakModes : Finset (ℤ × ℤ)
  leakCurl : ℤ × ℤ → ℝ
  leakVel : ℤ × ℤ → ℝ
  leakStrain : ℤ × ℤ → ℝ
  potentialStrainCost : ℤ × ℤ → ℝ
  potentialVelCost : ℤ × ℤ → ℝ
  potentialCurlCost : ℤ × ℤ → ℝ
  pairingStrainCost : ℤ × ℤ → ℝ
  rowStrainCost : ℤ × ℤ → ℝ
  rowVelCost : ℤ × ℤ → ℝ
  bandMap : ℤ × ℤ → V → ℝ × ℝ → Fin 12 → ℂ
  bandSlack : ℝ
  rowFull : Matrix (Fin rowCount) (Fin rowCount) ℂ
  budget : ℤ × ℤ → TailBand.TailBudget
  topBlock : ℤ × ℤ → Matrix V V ℂ
  rowLabel : Fin rowCount → ℤ × ℤ
  rowTest : Fin rowCount → ℕ
  rowTailTest : Fin rowCount → ℤ × ℤ → ℝ × ℝ → Fin 12 → ℂ
  leakWeight : ℤ × ℤ → ℝ
  rowKappaCost : ℝ
  actuatorModel : ℕ → ℝ → Space → Space
  actuatorRows : Finset (ℤ × ℤ)
  actuatorCost : ℝ
  actuatorErr : ℝ
  freqCost : ℤ × ℤ → ℝ
  errorCost : ℝ
  deactCost : ℝ
  longLowCost : ℝ
  longHighCost : ℝ
  bandCurlAllowance : ℤ × ℤ → ℝ
  bandVelAllowance : ℤ × ℤ → ℝ

structure AssemblyEntry (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) where
  blocks : (K : Fin D.mesh.count) → CellBlocks (CellVars D R K)

variable (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)

def restrictData (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (x : CellVars D R K → ℂ) :
    ((R.layouts K).layout ι.1).Datum → ℂ :=
  fun d => x (Sum.inl (Sum.inl ⟨ι, d⟩))

def linearField {V : Type} [Fintype V] (S : V → ℝ × ℝ → Fin 12 → ℂ) (x : V → ℂ) (p : ℝ × ℝ) : Fin 12 → ℂ :=
  fun j => ∑ d, x d * S d p j

open Classical in
def creditVelDemand (K : Fin D.mesh.count) (ι : ℤ × ℤ) (p : ℝ × ℝ) : ℝ :=
  ∑ j, if (labelHarmonic D.azimuthOrder ι = flipLabel (R.creditPatch j).label ∨
      labelHarmonic D.azimuthOrder ι = -(flipLabel (R.creditPatch j).label)) ∧ p ∈ (R.creditPatch j).region
    then (R.creditPatch j).charge p else 0

def turnMatrix (n : ℤ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(n : ℂ) * Complex.I, -1, 0; 1, (n : ℂ) * Complex.I, 0; 0, 0, (n : ℂ) * Complex.I]

variable (A : AssemblyEntry D R)

def totalStrainCost {V : Type} (B : CellBlocks V) (ι : ℤ × ℤ) : ℝ :=
  B.potentialStrainCost ι + B.pairingStrainCost ι + B.rowStrainCost ι

def totalVelCost {V : Type} (B : CellBlocks V) (ι : ℤ × ℤ) : ℝ :=
  B.potentialVelCost ι + B.rowVelCost ι

structure EntryChargesRegular (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) : Prop where
  measurable : ∀ K ι, AEStronglyMeasurable (R.entryCharges K ι).curlCharge (volume.restrict (D.mesh.box K).rect) ∧
    AEStronglyMeasurable (R.entryCharges K ι).gradCharge (volume.restrict (D.mesh.box K).rect) ∧
    AEStronglyMeasurable (R.entryCharges K ι).velCharge (volume.restrict (D.mesh.box K).rect) ∧
    AEStronglyMeasurable ((D.charges (some K)).curl ι) (volume.restrict (D.mesh.box K).rect) ∧
    AEStronglyMeasurable ((D.charges (some K)).product ι) (volume.restrict (D.mesh.box K).rect) ∧
    AEStronglyMeasurable ((D.charges (some K)).gradient ι) (volume.restrict (D.mesh.box K).rect) ∧
    AEStronglyMeasurable ((D.charges (some K)).length ι) (volume.restrict (D.mesh.box K).rect)
  bounded : ∀ K, ∃ c : ℝ, ∀ ι, ∀ p ∈ (D.mesh.box K).rect,
    |(R.entryCharges K ι).curlCharge p| ≤ c ∧ |(R.entryCharges K ι).gradCharge p| ≤ c ∧
    |(R.entryCharges K ι).velCharge p| ≤ c ∧ |(R.entryCharges K ι).stretchConst| ≤ c ∧
    |(D.charges (some K)).curl ι p| ≤ c ∧ |(D.charges (some K)).product ι p| ≤ c ∧
    |(D.charges (some K)).gradient ι p| ≤ c ∧ c⁻¹ ≤ (D.charges (some K)).length ι p ∧
    (D.charges (some K)).length ι p ≤ c

structure FieldRegular (D : CellLayerData k C nE nM) : Prop where
  mesh_valid : IsCellMesh D.mesh
  azimuth_pos : 1 ≤ D.azimuthOrder
  model_state : ∃ B : ℝ, CoerciveWeak.IsWeakSecondDerivState D.given D.givenHess B
  model_harmonics : Bridge.IsHarmonicExpansion D.givenLabels D.given D.givenHess
  hessian_symmetric : ∀ σ y u w, D.givenHess σ y u w = D.givenHess σ y w u
  admissible : ∃ e₁ e₂ e₃ : ℝ, ∀ q ∈ D.cert.params, CoerciveWeak.IsAdmissibleWeak (D.pieces q) (D.cert.period q)
    (D.bounds q) D.cert.weightFn D.given D.givenHess D.cert.weight e₁ e₂ e₃
  bounds_measurable : ∀ q ∈ D.cert.params, Bridge.HasMeasurableBoundData (D.pieces q) (D.bounds q)
  mode_class : Bridge.IsModeClass D.cert.symmetries D.azimuthOrder
  actuators : ∀ i, ∃ S : Finset (ℤ × ℤ), Instance.ActuatorShapeFacts D.azimuthOrder S (D.cert.actuator i)

structure AssemblyRegular (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) : Prop where
  field : FieldRegular D
  charges : EntryChargesRegular D R
  pair_profiles : ∀ K g ι a b, AEStronglyMeasurable (fun p => R.pairProfile K g ι p a b)
      (volume.restrict (D.mesh.box K).rect) ∧ ∃ c : ℝ, ∀ p ∈ (D.mesh.box K).rect, ‖R.pairProfile K g ι p a b‖ ≤ c
  leaves : ∀ K ι i j, AEStronglyMeasurable (fun p => (R.leaves K).localMatrix ι p i j)
      (volume.restrict (D.mesh.box K).rect) ∧ ∃ c : ℝ, ∀ p ∈ (D.mesh.box K).rect, ‖(R.leaves K).localMatrix ι p i j‖ ≤ c

end Residual

section StageConditions

variable {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)

def sourceSum {V : Type} [Fintype V] (B : CellBlocks V) (ι : ℤ × ℤ) (x : V → ℂ) (p : ℝ × ℝ) : Fin 12 → ℂ :=
  fun j => linearField (B.potentialSource ι) x p j + linearField (B.pairingSource ι) x p j

def gradSlot (j : Fin 9) : Fin 12 := ⟨j.val, by omega⟩

def turnedVec (n : ℤ) (p : ℝ × ℝ) (U : Fin 12 → ℂ) (j : Fin 9) : ℂ :=
  U (gradSlot j) + if j.val % 3 = 1 then
    (p.1 : ℂ) * ∑ b : Fin 3, (starRingEnd ℂ) ((turnMatrix n)⁻¹ b ⟨j.val / 3, by omega⟩) * U ⟨9 + b.val, by omega⟩
  else 0

def turnedSource {V : Type} [Fintype V] (B : CellBlocks V) (ι : ℤ × ℤ) (x : V → ℂ) (p : ℝ × ℝ) : Fin 9 → ℂ :=
  turnedVec (labelAzimuth D.azimuthOrder ι) p (sourceSum B ι x p)

def turnedRowBand {V : Type} (B : CellBlocks V) (i : Fin B.rowCount) (ι : ℤ × ℤ) (p : ℝ × ℝ) : Fin 9 → ℂ :=
  turnedVec (labelAzimuth D.azimuthOrder ι) p (B.rowBand i ι p)

def bandEliminated {V : Type} [Fintype V] (K : Fin D.mesh.count) (B : CellBlocks V) (x : V → ℂ) : ℝ :=
  ∑ ι ∈ D.mesh.band K, ∫ p in (D.mesh.box K).rect, p.1 *
    (∑ j : Fin 9, B.bandWeight ι (gradSlot j) * ‖linearField (B.bandMap ι) x p (gradSlot j)‖ ^ 2
      - 2 * (∑ j : Fin 9, (starRingEnd ℂ) (linearField (B.bandMap ι) x p (gradSlot j)) * turnedSource D B ι x p j).re
      - ∑ j : Fin 9, ‖turnedSource D B ι x p j - (B.bandWeight ι (gradSlot j) : ℂ) * linearField (B.bandMap ι) x p (gradSlot j)‖ ^ 2
          / (B.bandWeight ι (gradSlot j) * B.bandSlack))

def rowsEliminated {V : Type} [Fintype V] (K : Fin D.mesh.count) (B : CellBlocks V) (x : V → ℂ) : ℝ :=
  Coupling.inverseWeightedSq B.rowFull (B.rowMap *ᵥ x - fun i => ∑ ι ∈ D.mesh.band K, ∫ p in (D.mesh.box K).rect,
    (p.1 : ℂ) * ∑ j : Fin 9, linearField (B.bandMap ι) x p (gradSlot j) * (starRingEnd ℂ) (turnedRowBand D B i ι p j))

def bandGram {V : Type} (K : Fin D.mesh.count) (B : CellBlocks V) : Matrix (Fin B.rowCount) (Fin B.rowCount) ℂ :=
  fun i i' => ∑ ι ∈ D.mesh.band K, ∫ p in (D.mesh.box K).rect,
    (p.1 : ℂ) * ∑ j : Fin 9, (starRingEnd ℂ) (turnedRowBand D B i ι p j) * turnedRowBand D B i' ι p j
      / (B.bandWeight ι (gradSlot j) : ℂ)

def IsBoundedOnCell (K : Fin D.mesh.count) (f : ℝ × ℝ → ℂ) : Prop :=
  AEStronglyMeasurable f (volume.restrict (D.mesh.box K).rect) ∧ ∃ c : ℝ, ∀ p ∈ (D.mesh.box K).rect, ‖f p‖ ≤ c

structure EliminationConditions (A : AssemblyEntry D R) (S : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop) : Prop where
  mesh_valid : IsCellMesh D.mesh
  residual_value_le : ∀ K (x : CellVars D R K → ℂ), S K x → quadFormValue (R.cellForm K - energyLeafForm D R K) x
    ≤ quadFormValue (A.blocks K).potentialKept x + quadFormValue (A.blocks K).pairingKept x
      - quadFormValue (A.blocks K).top x + bandEliminated D K (A.blocks K) x + rowsEliminated D K (A.blocks K) x
  band_weight_pos : ∀ K, ∀ ι ∈ D.mesh.band K, (∀ j : Fin 9, 0 < (A.blocks K).bandWeight ι (gradSlot j)) ∧
    ∀ b : Fin 3, 0 ≤ (A.blocks K).bandWeight ι ⟨9 + b.val, by omega⟩
  band_turn : ∀ K, ∀ ι ∈ D.mesh.band K, labelAzimuth D.azimuthOrder ι ≠ 0 ∧ labelAzimuth D.azimuthOrder ι ^ 2 ≠ 1
  band_slack : ∀ K, 0 ≤ (A.blocks K).bandSlack ∧ (A.blocks K).bandSlack < 1
  slack_zero : ∀ K, (A.blocks K).bandSlack = 0 → ∀ ι ∈ D.mesh.band K, ∀ (x : CellVars D R K → ℂ), S K x → ∀ p (j : Fin 9),
    turnedSource D (A.blocks K) ι x p j
      = ((A.blocks K).bandWeight ι (gradSlot j) : ℂ) * linearField ((A.blocks K).bandMap ι) x p (gradSlot j)
  fields_bounded : ∀ K, ∀ ι ∈ D.mesh.band K, ∀ j, (∀ d, IsBoundedOnCell D K (fun p => (A.blocks K).potentialSource ι d p j)) ∧
    (∀ d, IsBoundedOnCell D K (fun p => (A.blocks K).pairingSource ι d p j)) ∧
    (∀ d, IsBoundedOnCell D K (fun p => (A.blocks K).bandMap ι d p j)) ∧
    (∀ i, IsBoundedOnCell D K (fun p => (A.blocks K).rowBand i ι p j))
  row_weight_pos : ∀ K, (A.blocks K).rowWeight.PosDef
  row_full_dominates : ∀ K, ((A.blocks K).rowFull - (A.blocks K).rowWeight
    - ((1 - (A.blocks K).bandSlack)⁻¹ : ℂ) • bandGram D K (A.blocks K)).PosSemidef

structure TailConditions (A : AssemblyEntry D R) : Prop where
  cell_conditions : CellCalculusConditions D R
  budget_holds : ∀ K, ∀ ι ∈ D.mesh.resolved K, ((A.blocks K).budget ι).Holds (D.mesh.box K)
    ((R.layouts K).layout ι).degCoef (|labelAzimuth D.azimuthOrder ι| : ℝ)
  hess_floor : ∀ K, ∀ ι ∈ D.mesh.resolved K, ((A.blocks K).budget ι).hessFloor = (R.leaves K).hessFloor ι
  curl_floor : ∀ K, ∀ ι ∈ D.mesh.resolved K, ((A.blocks K).budget ι).curlGradFloor = (R.leaves K).curlHessFloor ι
  strain_cost : ∀ K, ∀ ι ∈ D.mesh.resolved K, totalStrainCost (A.blocks K) ι
    ≤ ((A.blocks K).budget ι).gradAbsorb + ((A.blocks K).budget ι).gradPotential + ((A.blocks K).budget ι).gradLeak + ((A.blocks K).budget ι).globalLeak
  curl_cost : ∀ K, ∀ ι ∈ D.mesh.resolved K, 0 ≤ (A.blocks K).potentialCurlCost ι ∧
    (A.blocks K).potentialCurlCost ι ≤ ((A.blocks K).budget ι).curlAbsorb
  vel_cost : ∀ K, ∀ ι ∈ D.mesh.resolved K, totalVelCost (A.blocks K) ι
    ≤ ((A.blocks K).budget ι).velAbsorb + ((A.blocks K).budget ι).velPotential + ((A.blocks K).budget ι).velLeak
  top_eq : ∀ K, (A.blocks K).top = ∑ ι ∈ D.mesh.resolved K,
    (((A.blocks K).budget ι).velCharge : ℂ) • (A.blocks K).topBlock ι

def topValue (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (x : CellVars D R K → ℂ) : ℝ :=
  (radialEigen (D.mesh.box K) ((R.layouts K).layout ι.1).degCoef)⁻¹ *
      ∑ n : ((R.layouts K).layout ι.1).modes, ∑ a : Fin 3, ∑ j : Fin (((R.layouts K).layout ι.1).degCoef + 1),
        ∑ l : Fin (((R.layouts K).layout ι.1).degCoef + 1),
          (if ((R.layouts K).layout ι.1).degCoef ≤ j.val + 1 then
            ‖restrictData D R K ι x (CellDatum.lowStrain n a 0 j l)‖ ^ 2 else 0)
    + (heightEigen (D.mesh.box K) ((R.layouts K).layout ι.1).degCoef)⁻¹ *
      ∑ n : ((R.layouts K).layout ι.1).modes, ∑ a : Fin 3, ∑ j : Fin (((R.layouts K).layout ι.1).degCoef + 1),
        ∑ l : Fin (((R.layouts K).layout ι.1).degCoef + 1),
          (if j.val + 1 ≤ ((R.layouts K).layout ι.1).degCoef ∧ ((R.layouts K).layout ι.1).degCoef ≤ l.val + 1 then
            ‖restrictData D R K ι x (CellDatum.lowStrain n a 2 j l)‖ ^ 2 else 0)

end StageConditions

section Rows

variable {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)

def testAt (K : Fin D.mesh.count) (ι : ℤ × ℤ) (j : ℕ) (c : Fin 3) (p : ℝ × ℝ) : ℂ :=
  (D.rows.testField K ι j c).eval (D.mesh.box K) p

def rowGram {V : Type} (K : Fin D.mesh.count) (B : CellBlocks V) : Matrix (Fin B.rowCount) (Fin B.rowCount) ℂ :=
  fun i i' => if B.rowLabel i = B.rowLabel i' then ∫ p in (D.mesh.box K).rect, (p.1 : ℂ) * ∑ c : Fin 3,
    testAt D K (B.rowLabel i) (B.rowTest i') c p * (starRingEnd ℂ) (testAt D K (B.rowLabel i) (B.rowTest i) c p) else 0

def scaledRowGram {V : Type} (K : Fin D.mesh.count) (B : CellBlocks V) (c : ℤ × ℤ → ℝ) :
    Matrix (Fin B.rowCount) (Fin B.rowCount) ℂ :=
  fun i i' => rowGram D K B i i' / (c (B.rowLabel i) : ℂ)

def leakGram {V : Type} (K : Fin D.mesh.count) (B : CellBlocks V) : Matrix (Fin B.rowCount) (Fin B.rowCount) ℂ :=
  scaledRowGram D K B B.leakWeight

def rowBaseWeight {V : Type} (K : Fin D.mesh.count) (B : CellBlocks V) : Matrix (Fin B.rowCount) (Fin B.rowCount) ℂ :=
  fun i i' => rowGram D K B i i' / (D.rows.testWeight K (B.rowLabel i) : ℂ)

def tailGramPart {V : Type} (K : Fin D.mesh.count) (B : CellBlocks V) (strain : Bool) (ι : ℤ × ℤ) :
    Matrix (Fin B.rowCount) (Fin B.rowCount) ℂ :=
  fun i i' => ∫ p in (D.mesh.box K).rect, ((D.mesh.box K).lineWeight p.1 : ℂ) *
    ∑ j : Fin 12, if decide (j.val < 9) = strain then
      (starRingEnd ℂ) (B.rowTailTest i ι p j) * B.rowTailTest i' ι p j else 0

structure RowConditions (A : AssemblyEntry D R) : Prop where
  mesh_valid : IsCellMesh D.mesh
  label_tested : ∀ K i, (A.blocks K).rowLabel i ∈ D.mesh.tested K
  test_range : ∀ K i, (A.blocks K).rowTest i < D.rows.testCount K ((A.blocks K).rowLabel i)
  rows_injective : ∀ K i i', (A.blocks K).rowLabel i = (A.blocks K).rowLabel i' →
    (A.blocks K).rowTest i = (A.blocks K).rowTest i' → i = i'
  rows_onto : ∀ K, ∀ ι ∈ D.mesh.tested K, ∀ j < D.rows.testCount K ι,
    ∃ i, (A.blocks K).rowLabel i = ι ∧ (A.blocks K).rowTest i = j
  leak_weight_pos : ∀ K, ∀ ι ∈ D.mesh.tested K, 0 < (A.blocks K).leakWeight ι
  gram_pos : ∀ K, (rowGram D K (A.blocks K)).PosDef
  kappa_cost_nonneg : ∀ K, 0 ≤ (A.blocks K).rowKappaCost
  kappa_cell : ∀ K, (A.blocks K).rowKappaCost ≤ R.kappaCost K
  costs_pos : ∀ K, ∀ ι ∈ D.mesh.resolved K, 0 < (A.blocks K).rowStrainCost ι ∧ 0 < (A.blocks K).rowVelCost ι
  weight_dominates : ∀ K, ((A.blocks K).rowWeight - rowBaseWeight D K (A.blocks K)
    - ∑ ι ∈ D.mesh.resolved K, (((A.blocks K).rowStrainCost ι)⁻¹ : ℂ) • tailGramPart D K (A.blocks K) true ι
    - ∑ ι ∈ D.mesh.resolved K, (((A.blocks K).rowVelCost ι)⁻¹ : ℂ) • tailGramPart D K (A.blocks K) false ι
    - leakGram D K (A.blocks K)).PosSemidef
  tail_test_bounded : ∀ K i, ∀ ι ∈ D.mesh.resolved K, ∀ j,
    IsBoundedOnCell D K (fun p => (A.blocks K).rowTailTest i ι p j)

end Rows

section Credits

variable {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)

end Credits

section PotentialPairing

variable {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)

def lowGrad (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (x : CellVars D R K → ℂ) (p : ℝ × ℝ) :
    Fin 3 → Fin 3 → ℂ :=
  fun a b => ∑ n : ((R.layouts K).layout ι.1).modes,
    lowStrainOf ((R.layouts K).layout ι.1) (restrictData D R K ι x) n a b p

def lowVel (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (x : CellVars D R K → ℂ) (p : ℝ × ℝ) : Fin 3 → ℂ :=
  fun a => ∑ n : ((R.layouts K).layout ι.1).modes,
    lowVelocityOf ((R.layouts K).layout ι.1) (restrictData D R K ι x) n a p

def lowProfile (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (x : CellVars D R K → ℂ) (p : ℝ × ℝ) : Fin 12 → ℂ :=
  pairVec (lowGrad D R K ι x p) (lowVel D R K ι x p)

def sesq12 (M : Matrix (Fin 12) (Fin 12) ℂ) (U U' : Fin 12 → ℂ) : ℂ :=
  ∑ i, ∑ j, (starRingEnd ℂ) (U i) * M i j * U' j

def modelBilin (S Gω : Fin 3 → Fin 3 → ℂ) (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) (a' : Fin 3 → ℂ)
    (g' : Fin 3 × Fin 3 → ℂ) : ℂ :=
  -(∑ i : Fin 3, ∑ j : Fin 3, curlOfGrad g i * S i j * curlOfGrad g' j)
    + ∑ j : Fin 3, (∑ l : Fin 3, a l * Gω j l) * curlOfGrad g' j
    + (1 / 2 : ℂ) * ∑ i : Fin 3, ∑ l : Fin 3, ∑ n : Fin 3, ∑ j : Fin 3,
        (alternatingSymbol i l n : ℂ) * Gω j l * g (i, j) * a' n

def modelTriple (S Gω : Fin 3 → Fin 3 → ℂ) (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) (a' : Fin 3 → ℂ)
    (g' : Fin 3 × Fin 3 → ℂ) : ℂ :=
  (modelBilin S Gω a g a' g' + modelBilin S Gω a' g' a g) / 2

def velOf (U : Fin 12 → ℂ) : Fin 3 → ℂ := fun a => U ⟨9 + a.val, by omega⟩

def gradOf (U : Fin 12 → ℂ) : Fin 3 × Fin 3 → ℂ := fun ab => U ⟨3 * ab.1.val + ab.2.val, by omega⟩

def pairArray (s : Fin 3 → Fin 3 → ℂ) : Fin 3 × Fin 3 → ℂ := fun ab => s ab.1 ab.2

def splitCharge (σc cs cv : ℝ) (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) : ℝ :=
  σc * cnormSq (curlOfGrad g) + cs * cnormSq g + cv * cnormSq a

structure PotentialData (V : Type) where
  couplingModel : ℤ × ℤ → ℝ × ℝ → Matrix (Fin 12) (Fin 12) ℂ
  bandProjection : Matrix V V ℂ
  portForm : Matrix V V ℂ
  groupCount : ℕ
  groupModes : Fin groupCount → Finset (ℤ × ℤ)
  groupStrain : Fin groupCount → ℝ
  groupGrad : Fin groupCount → ℝ
  groupBalance : Fin groupCount → ℝ
  groupWave : Fin groupCount → Bridge.CrossWaveEntry
  groupPartners : Fin groupCount → Finset (ℤ × ℤ)
  rowPartners : Fin groupCount → Finset (ℤ × ℤ)
  groupVel : Fin groupCount → ℝ
  groupHarmonics : Fin groupCount → Finset (ℤ × ℤ)
  groupKappa : Fin groupCount → ℝ
  groupShift : Fin groupCount → ℤ
  groupCurl : Fin groupCount → ℝ
  length : ℝ
  epsLength : ℝ
  epsStrain : ℝ
  epsGrad : ℝ
  strainBalance : ℤ × ℤ → ℝ
  velBalance : ℤ × ℤ → ℝ
  harmonicLabels : Finset (ℤ × ℤ)
  highStrain : ℝ
  highGrad : ℝ
  youngCurl : ℝ
  youngStrain : ℝ
  youngVel : ℝ
  longStrain : ℝ
  longGrad : ℝ
  longBalance : ℝ
  longCut : ℕ

structure PairingData (k : ℕ) where
  gammaModes : Finset (ℤ × ℤ)
  gammaWeight : ℤ × ℤ → ℝ
  gammaGram : ℤ × ℤ → Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ

structure CouplingEntries (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) where
  potential : (K : Fin D.mesh.count) → PotentialData (CellVars D R K)
  pairing : Fin D.mesh.count → PairingData k

def isPressureDatum (L : CellLayout) : L.Datum → Bool
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => true
  | _ => false

def upperPart (K : Fin D.mesh.count) (P : PotentialData (CellVars D R K)) (x : CellVars D R K → ℂ) :
    CellVars D R K → ℂ :=
  x - P.bandProjection *ᵥ x

def bandPart (K : Fin D.mesh.count) (P : PotentialData (CellVars D R K)) (x : CellVars D R K → ℂ) :
    CellVars D R K → ℂ :=
  P.bandProjection *ᵥ x

def epsOwnCharge {V : Type} (P : PotentialData V) (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) : ℝ :=
  splitCharge (2 * P.epsStrain) (3 / (2 * Real.sqrt 2) * P.epsGrad * (P.epsLength + P.length))
    (2 * (3 / (2 * Real.sqrt 2)) * P.epsGrad / P.epsLength) a g

open Classical in
def longFactor {V : Type} (P : PotentialData V) (ι : ℤ × ℤ) : ℝ :=
  if |ι.1| ≤ (P.longCut : ℤ) then P.longBalance else 1 + 1 / P.longBalance

def longOwnCharge {V : Type} (P : PotentialData V) (ι : ℤ × ℤ) (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) : ℝ :=
  longFactor P ι * splitCharge (2 * P.longStrain) (3 / (2 * Real.sqrt 2) * P.longGrad * (P.epsLength + P.length))
    (2 * (3 / (2 * Real.sqrt 2)) * P.longGrad / P.epsLength) a g

def groupCharge {V : Type} (P : PotentialData V) (i : Fin P.groupCount) (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) : ℝ :=
  splitCharge (P.groupStrain i) (P.groupKappa i / 2 * P.groupGrad i * P.length)
    (P.groupKappa i / 2 * P.groupGrad i / P.length) a g

def couplingPair (K : Fin D.mesh.count) (P : PotentialData (CellVars D R K)) (x y : CellVars D R K → ℂ) : ℝ :=
  ∑ ι : D.mesh.resolved K, ∑ ι' : D.mesh.resolved K, ∫ p in (D.mesh.box K).rect,
    p.1 * (sesq12 (P.couplingModel (ι.1 - ι'.1) p) (lowProfile D R K ι x p) (lowProfile D R K ι' y p)).re

def absorbValue (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (x : CellVars D R K → ℂ) (p : ℝ × ℝ) : ℝ :=
  (R.leaves K).curlAbsorb ι.1 * curlSq (lowGrad D R K ι x p) + (R.leaves K).strainAbsorb ι.1 * sumSq (lowGrad D R K ι x p)
    + (R.leaves K).velocityAbsorb ι.1 * vecSq (lowVel D R K ι x p)

def potentialExact (K : Fin D.mesh.count) (P : PotentialData (CellVars D R K)) (x : CellVars D R K → ℂ) : ℝ :=
  couplingPair D R K P (upperPart D R K P x) (upperPart D R K P x)
    + 2 * couplingPair D R K P (upperPart D R K P x) (bandPart D R K P x)
    - ∑ ι : D.mesh.resolved K, (∫ p in (D.mesh.box K).rect,
        p.1 * sesqValue ((R.leaves K).localMatrix ι.1 p) (lowProfile D R K ι (bandPart D R K P x) p))
    - ∑ ι : D.mesh.resolved K, (∫ p in (D.mesh.box K).rect,
        (D.mesh.box K).lineWeight p.1 * absorbValue D R K ι (bandPart D R K P x) p)
    - quadFormValue P.portForm x
    - ∑ i, P.groupBalance i * ∑ ι : D.mesh.resolved K, (if ι.1 ∈ P.groupModes i then ∫ p in (D.mesh.box K).rect,
        p.1 * groupCharge P i
          (lowVel D R K ι (upperPart D R K P x) p) (pairArray (lowGrad D R K ι (upperPart D R K P x) p)) else 0)
    - ∑ ι : D.mesh.resolved K, (∫ p in (D.mesh.box K).rect,
        p.1 * epsOwnCharge P
          (lowVel D R K ι (upperPart D R K P x) p) (pairArray (lowGrad D R K ι (upperPart D R K P x) p)))
    - ∑ ι : D.mesh.resolved K, (∫ p in (D.mesh.box K).rect,
        p.1 * longOwnCharge P ι.1
          (lowVel D R K ι (upperPart D R K P x) p) (pairArray (lowGrad D R K ι (upperPart D R K P x) p)))

def strainOfVec (U : Fin 12 → ℂ) : Fin 3 → Fin 3 → ℂ := fun a b => gradOf U (a, b)

def lowAt (K : Fin D.mesh.count) (x : CellVars D R K → ℂ) (ι : ℤ × ℤ) (p : ℝ × ℝ) : Fin 12 → ℂ :=
  if h : ι ∈ D.mesh.resolved K then lowProfile D R K ⟨ι, h⟩ x p else 0

def upperProfiles (K : Fin D.mesh.count) (P : PotentialData (CellVars D R K)) (x : CellVars D R K → ℂ) :
    ℤ × ℤ → ℝ × ℝ → Fin 12 → ℂ :=
  lowAt D R K (upperPart D R K P x)

def highOwnCharge {V : Type} (P : PotentialData V) (U : Fin 12 → ℂ) : ℝ :=
  P.youngCurl * P.highStrain * curlSq (strainOfVec U)
    + 3 / (2 * Real.sqrt 2) * P.highGrad * (P.youngStrain * sumSq (strainOfVec U) + P.youngVel * vecSq (velOf U))

def highOwnAmount {V : Type} (K : Fin D.mesh.count) (P : PotentialData V) (S : Finset (ℤ × ℤ))
    (X : ℤ × ℤ → ℝ × ℝ → Fin 12 → ℂ) : ℝ :=
  ∑ ι ∈ S, ∫ p in (D.mesh.box K).rect, p.1 * highOwnCharge P (X ι p)

def couplingTailFull (K : Fin D.mesh.count) (P : PotentialData (CellVars D R K)) (x : CellVars D R K → ℂ)
    (ι : D.mesh.resolved K) (strain : Bool) : ℝ :=
  ∑ j : Fin 12, if decide (j.val < 9) = strain then
    (D.mesh.box K).tailNormSq (if strain then ((R.layouts K).layout ι.1).degCoef else ((R.layouts K).layout ι.1).degCoef - 1)
      (fun p => ((CellScalars.rHat (D.mesh.box K) p : ℝ) : ℂ) *
        ((∑ ι' : D.mesh.resolved K, ∑ j', P.couplingModel (ι.1 - ι'.1) p j j' * lowProfile D R K ι' (upperPart D R K P x) p j')
          + ∑ j', (R.leaves K).localMatrix ι.1 p j j' * lowProfile D R K ι (upperPart D R K P x) p j')) else 0

def rHatMax (K : Fin D.mesh.count) : ℝ :=
  (D.mesh.box K).r₂ / (D.mesh.box K).lineWeight (D.mesh.box K).r₂

open Classical in
def modelLabels (K : Fin D.mesh.count) : Finset (ℤ × ℤ) :=
  (D.model.velocity.labels K ∪ D.model.vorticity.labels K ∪ D.model.strain.labels K ∪
      D.model.vorticityGrad.labels K).filter fun α =>
    ∃ p ∈ (D.mesh.box K).rect,
      (∃ a, D.model.velocity.planeValue D.mesh.box K α a p ≠ 0) ∨
      (∃ a, D.model.vorticity.planeValue D.mesh.box K α a p ≠ 0) ∨
      (∃ a b, D.model.strain.planeValue D.mesh.box K α a b p ≠ 0) ∨
      (∃ a b, D.model.vorticityGrad.planeValue D.mesh.box K α a b p ≠ 0)

structure PotentialConditions (A : AssemblyEntry D R) (P : CouplingEntries D R) (S : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop) : Prop where
  mesh_valid : IsCellMesh D.mesh
  cell_conditions : CellCalculusConditions D R
  kept_le : ∀ K (x : CellVars D R K → ℂ), S K x → quadFormValue (A.blocks K).potentialKept x
    ≤ potentialExact D R K (P.potential K) x
      - highOwnAmount D K (P.potential K) (D.mesh.resolved K) (upperProfiles D R K (P.potential K) x)
  port_dominates : ∀ K (x : CellVars D R K → ℂ), S K x →
    ∑ ι : D.mesh.resolved K, (couplingTailFull D R K (P.potential K) x ι true / (P.potential K).strainBalance ι.1
      + couplingTailFull D R K (P.potential K) x ι false / (P.potential K).velBalance ι.1)
      ≤ quadFormValue (P.potential K).portForm x
  balance_pos : ∀ K, ∀ ι ∈ D.mesh.resolved K, 0 < (P.potential K).strainBalance ι ∧ 0 < (P.potential K).velBalance ι
  group_pos : ∀ K i, 0 < (P.potential K).groupBalance i ∧ 0 ≤ (P.potential K).groupStrain i ∧
    0 ≤ (P.potential K).groupGrad i
  length_pos : ∀ K, 0 < (P.potential K).length
  eps_length_pos : ∀ K, 0 < (P.potential K).epsLength
  group_kappa : ∀ K i, (P.potential K).groupKappa i = Real.sqrt (7 / 2) ∨ (P.potential K).groupKappa i = Real.sqrt (9 / 2)
  eps_nonneg : ∀ K, 0 ≤ (P.potential K).epsStrain ∧ 0 ≤ (P.potential K).epsGrad
  strain_cost : ∀ K, ∀ ι ∈ D.mesh.resolved K,
    (R.leaves K).strainAbsorb ι + (P.potential K).strainBalance ι
        + rHatMax D K * (2 * (P.potential K).highStrain / (P.potential K).youngCurl
          + 3 / (2 * Real.sqrt 2) * (P.potential K).highGrad / (P.potential K).youngVel)
      ≤ (A.blocks K).potentialStrainCost ι
  vel_cost : ∀ K, ∀ ι ∈ D.mesh.resolved K,
    (R.leaves K).velocityAbsorb ι + (P.potential K).velBalance ι
        + rHatMax D K * (3 / (2 * Real.sqrt 2) * (P.potential K).highGrad / (P.potential K).youngStrain)
      ≤ (A.blocks K).potentialVelCost ι
  labels_iff : ∀ K α, α ∈ (P.potential K).harmonicLabels ↔ labelHarmonic D.azimuthOrder α ∈ D.givenLabels
  source_eq : ∀ K, ∀ ι' ∈ D.mesh.band K, ∀ (x : CellVars D R K → ℂ), S K x → ∀ p j,
    linearField ((A.blocks K).potentialSource ι') x p j
      = ∑ ι : D.mesh.resolved K, ∑ j', (P.potential K).couplingModel (ι' - ι.1) p j j'
          * lowProfile D R K ι (upperPart D R K (P.potential K) x) p j'
  source_bounded : ∀ K, ∀ ι ∈ D.mesh.band K, ∀ d j,
    IsBoundedOnCell D K (fun p => (A.blocks K).potentialSource ι d p j)
  high_ge : ∀ K, (D.modelErrors K).strainHigh ≤ (P.potential K).highStrain ∧
    (D.modelErrors K).vorticityGradHigh ≤ (P.potential K).highGrad
  young_pos : ∀ K, 0 < (P.potential K).youngCurl ∧ 0 < (P.potential K).youngStrain ∧ 0 < (P.potential K).youngVel
  band_charges : ∀ K, ∀ ι ∈ D.mesh.band K, ∀ p ∈ (D.mesh.box K).rect,
    (P.potential K).epsStrain + longFactor (P.potential K) ι * (P.potential K).longStrain
        + (P.potential K).highStrain / (P.potential K).youngCurl + (A.blocks K).bandCurlAllowance ι
      ≤ (R.entryCharges K ι).curlCharge p ∧
    (⨆ j : Fin 9, (A.blocks K).bandWeight ι ⟨j.val, by omega⟩)
        + 3 / (2 * Real.sqrt 2) * (((P.potential K).epsGrad + longFactor (P.potential K) ι * (P.potential K).longGrad)
          * (P.potential K).epsLength + (P.potential K).highGrad / (P.potential K).youngVel)
        + (if ι ∈ R.pairSlackLabels K then R.pairSlackWeight K ι else 0)
      ≤ (R.entryCharges K ι).gradCharge p ∧
    (⨆ j : Fin 3, (A.blocks K).bandWeight ι ⟨9 + j.val, by omega⟩)
        + 3 / (2 * Real.sqrt 2) * (((P.potential K).epsGrad + longFactor (P.potential K) ι * (P.potential K).longGrad)
          / (P.potential K).length + (P.potential K).highGrad / (P.potential K).youngStrain) + (A.blocks K).bandVelAllowance ι
      ≤ (R.entryCharges K ι).velCharge p
  leak_not_band : ∀ K, Disjoint (A.blocks K).leakModes (D.mesh.band K)
  partners_not_band : ∀ K i, Disjoint ((P.potential K).groupPartners i) (D.mesh.band K)
  partners_unresolved : ∀ K i, Disjoint ((P.potential K).groupPartners i) (D.mesh.resolved K)
  group_link : ∀ K, ∀ ι ∈ D.mesh.resolved K, ∀ α ∈ modelLabels D K, ι - α ∉ D.mesh.resolved K →
    ι - α ∉ D.mesh.band K → ∃ i, ι ∈ (P.potential K).groupModes i ∧ ι - α ∈ (P.potential K).groupPartners i ∧
      -α ∈ (P.potential K).groupHarmonics i
  group_in_labels : ∀ K i, ∀ β ∈ (P.potential K).groupHarmonics i, -β ∈ (P.potential K).harmonicLabels
  group_disjoint : ∀ K i j β, β ∈ (P.potential K).groupHarmonics i → β ∈ (P.potential K).groupHarmonics j → i = j
  model_harmonics : Bridge.IsHarmonicExpansion D.givenLabels D.given D.givenHess
  model_state : ∃ B : ℝ, CoerciveWeak.IsWeakSecondDerivState D.given D.givenHess B
  azimuth_pos : 1 ≤ D.azimuthOrder
  charges_regular : EntryChargesRegular D R
  regular : AssemblyRegular D R
  hessian_symmetric : ∀ σ y u w, D.givenHess σ y u w = D.givenHess σ y w u
  eps_box : ∀ K, ∀ ι ∈ D.mesh.resolved K,
    (P.potential K).epsStrain + longFactor (P.potential K) ι * (P.potential K).longStrain ≤ (R.leaves K).boxPairCurl ι ∧
    3 / (2 * Real.sqrt 2) * ((P.potential K).epsGrad + longFactor (P.potential K) ι * (P.potential K).longGrad)
        * (P.potential K).epsLength ≤ (R.leaves K).boxPairStrain ι ∧
    3 / (2 * Real.sqrt 2) * ((P.potential K).epsGrad + longFactor (P.potential K) ι * (P.potential K).longGrad)
        / (P.potential K).length ≤ (R.leaves K).boxPairVelocity ι
  long_ge : ∀ K, (R.long K).errStrain ≤ (P.potential K).longStrain ∧
    (R.long K).errVorticityGrad ≤ (P.potential K).longGrad
  long_cut : ∀ K, (P.potential K).longCut ≤ (R.long K).cut
  long_pos : ∀ K, 0 ≤ (P.potential K).longStrain ∧ 0 ≤ (P.potential K).longGrad ∧ 0 < (P.potential K).longBalance
  model_off_labels : ∀ K α, α ∉ (P.potential K).harmonicLabels → ∀ p ∈ (D.mesh.box K).rect,
    (P.potential K).couplingModel α p = 0
  strain_off_labels : ∀ K α, α ∉ D.model.strain.labels K → ∀ p ∈ (D.mesh.box K).rect, ∀ a b,
    D.model.strain.planeValue D.mesh.box K α a b p = 0
  vorticity_grad_off_labels : ∀ K α, α ∉ D.model.vorticityGrad.labels K → ∀ p ∈ (D.mesh.box K).rect, ∀ a b,
    D.model.vorticityGrad.planeValue D.mesh.box K α a b p = 0
  velocity_off_labels : ∀ K α, α ∉ D.model.velocity.labels K → ∀ p ∈ (D.mesh.box K).rect, ∀ a,
    D.model.velocity.planeValue D.mesh.box K α a p = 0
  vorticity_off_labels : ∀ K α, α ∉ D.model.vorticity.labels K → ∀ p ∈ (D.mesh.box K).rect, ∀ a,
    D.model.vorticity.planeValue D.mesh.box K α a p = 0
  allowance_nonneg : ∀ K, ∀ ι ∈ D.mesh.band K, 0 ≤ (A.blocks K).bandCurlAllowance ι ∧ 0 ≤ (A.blocks K).bandVelAllowance ι
  curl_cost : ∀ K, ∀ ι ∈ D.mesh.resolved K, (R.leaves K).curlAbsorb ι ≤ (A.blocks K).potentialCurlCost ι
  leak_unresolved : ∀ K, ∀ ι ∈ (A.blocks K).leakModes, ι ∉ D.mesh.resolved K
  charges_all : ∀ K, IsRegionChargeBound D.azimuthOrder (D.mesh.box K).rect D.given D.givenHess (D.charges (some K))
  stretch_const : ∀ K ι, ι ∉ D.mesh.resolved K → Real.sqrt (7 / 2) ≤ (R.entryCharges K ι).stretchConst
  projection_block : ∀ K (i j : CellVars D R K), (P.potential K).bandProjection i j ≠ 0 →
    ∃ d d' : CellVar D.mesh K (R.layouts K), i = Sum.inl (Sum.inl d) ∧ j = Sum.inl (Sum.inl d') ∧ d.1 = d'.1 ∧
      isPressureDatum ((R.layouts K).layout d.1.1) d.2 = false ∧ isPressureDatum ((R.layouts K).layout d'.1.1) d'.2 = false
  coupling_model : ∀ K α, ∀ p ∈ (D.mesh.box K).rect, ∀ U U' : Fin 12 → ℂ,
    sesq12 ((P.potential K).couplingModel α p) U U'
      = modelTriple (fun a b => D.model.strain.planeValue D.mesh.box K α a b p)
          (fun a b => D.model.vorticityGrad.planeValue D.mesh.box K α a b p)
          (velOf U') (gradOf U') (star (velOf U)) (star (gradOf U))
  eps_ge : ∀ K, (D.modelErrors K).strain ≤ (P.potential K).epsStrain ∧
    (D.modelErrors K).vorticityGrad ≤ (P.potential K).epsGrad
  group_wave : ∀ K i, Bridge.IsCrossWaveEntry ((P.potential K).groupWave i) ∧
    ((P.potential K).groupWave i).azimuthOrder = D.azimuthOrder ∧
    ((P.potential K).groupWave i).region = (D.mesh.box K).rect ∧
    ((P.potential K).groupWave i).strainBound = (P.potential K).groupStrain i ∧
    ((P.potential K).groupWave i).vorticityGradBound = (P.potential K).groupGrad i ∧
    ((P.potential K).groupWave i).balance = (P.potential K).groupBalance i ∧
    ((P.potential K).groupWave i).length = (P.potential K).length ∧
    (P.potential K).groupHarmonics i
      = ((P.potential K).groupWave i).waveModes.image (fun n => (n, (P.potential K).groupShift i)) ∧
    (∀ n p a b, ((P.potential K).groupWave i).strainMode n p (a, b)
      = D.model.strain.planeValue D.mesh.box K (n, (P.potential K).groupShift i) a b p) ∧
    (∀ n p a b, curlGradOfSecondDeriv (((P.potential K).groupWave i).vorticityGradMode n p) (a, b)
      = D.model.vorticityGrad.planeValue D.mesh.box K (n, (P.potential K).groupShift i) a b p) ∧
    ((P.potential K).groupKappa i = Real.sqrt (7 / 2) → ∀ p θ, ∑ j : Fin 3, ∑ n ∈ ((P.potential K).groupWave i).waveModes,
      Bridge.azimuthPhase D.azimuthOrder n θ * curlGradOfSecondDeriv (((P.potential K).groupWave i).vorticityGradMode n p) (j, j) = 0)
  credit_patches : ∀ j, Bridge.IsCreditPatch (R.creditPatch j)
  credit_lattice : ∀ j, IsLatticeHarmonic D.azimuthOrder (flipLabel (R.creditPatch j).label)
  credit_label_ne : ∀ j, (R.creditPatch j).label ≠ 0
  credit_deactivated : ∀ j K ι, (labelHarmonic D.azimuthOrder ι = flipLabel (R.creditPatch j).label ∨
      labelHarmonic D.azimuthOrder ι = -(flipLabel (R.creditPatch j).label)) →
    ι ∉ D.mesh.resolved K ∧ ι ∉ D.mesh.band K
  model_labels_in : ∀ K α, α ∉ (P.potential K).harmonicLabels → ∀ p ∈ (D.mesh.box K).rect,
    (∀ a, D.model.velocity.planeValue D.mesh.box K α a p = 0) ∧ (∀ a, D.model.vorticity.planeValue D.mesh.box K α a p = 0)
  long_labels_in : ∀ K α, α ∉ (P.potential K).harmonicLabels → ∀ p ∈ (D.mesh.box K).rect,
    (∀ a, labelVel D.azimuthOrder α (R.long K).velocity p a = 0) ∧
    (∀ a, labelVel D.azimuthOrder α (R.long K).vorticity p a = 0) ∧
    (∀ a b, labelGrad D.azimuthOrder α (R.long K).strain p (a, b) = 0) ∧
    (∀ a b, labelGrad D.azimuthOrder α (R.long K).vorticityGrad p (a, b) = 0)
  model_strain_symmetric : ∀ K α a b, ∀ p ∈ (D.mesh.box K).rect,
    D.model.strain.planeValue D.mesh.box K α a b p = D.model.strain.planeValue D.mesh.box K α b a p
  groups_cover : ∀ K, ∀ ι ∈ D.mesh.resolved K, ∀ ι', ι' ∉ D.mesh.resolved K → ι' ∉ D.mesh.band K →
    ι - ι' ∈ modelLabels D K → ∃ i, ι ∈ (P.potential K).groupModes i ∧ ι' ∈ (P.potential K).groupPartners i
  charges_cover : ∀ K ι, ι ∉ D.mesh.resolved K → ι ∉ D.mesh.band K → ∀ p ∈ (D.mesh.box K).rect,
    (∑ i, if ι ∈ (P.potential K).groupPartners i then
        (P.potential K).groupStrain i / (P.potential K).groupBalance i else 0)
      + (if ι ∈ (A.blocks K).leakModes then (A.blocks K).leakCurl ι else 0)
      + (if ∃ ι₀ ∈ D.mesh.resolved K, ι₀ - ι ∈ (P.potential K).harmonicLabels then (P.potential K).epsStrain + longFactor (P.potential K) ι * (P.potential K).longStrain
        + (P.potential K).highStrain / (P.potential K).youngCurl else 0)
      ≤ (R.entryCharges K ι).curlCharge p ∧
    (∑ i, if ι ∈ (P.potential K).groupPartners i then (P.potential K).groupKappa i / 2 * (P.potential K).length
        * (P.potential K).groupGrad i / (P.potential K).groupBalance i else 0)
      + (if ι ∈ (A.blocks K).leakModes then (A.blocks K).leakStrain ι else 0)
      + (if ι ∈ R.pairSlackLabels K then R.pairSlackWeight K ι else 0)
      + (if ∃ ι₀ ∈ D.mesh.resolved K, ι₀ - ι ∈ (P.potential K).harmonicLabels then 3 / (2 * Real.sqrt 2) * (((P.potential K).epsGrad + longFactor (P.potential K) ι * (P.potential K).longGrad)
          * (P.potential K).epsLength + (P.potential K).highGrad / (P.potential K).youngVel) else 0)
      ≤ (R.entryCharges K ι).gradCharge p ∧
    (∑ i, if ι ∈ (P.potential K).groupPartners i then (P.potential K).groupKappa i / 2 * (P.potential K).groupGrad i
        / ((P.potential K).length * (P.potential K).groupBalance i) else 0)
      + (if ι ∈ (A.blocks K).leakModes then (A.blocks K).leakVel ι else 0)
      + (if ∃ ι₀ ∈ D.mesh.resolved K, ι₀ - ι ∈ (P.potential K).harmonicLabels then 3 / (2 * Real.sqrt 2) * (((P.potential K).epsGrad + longFactor (P.potential K) ι * (P.potential K).longGrad)
          / (P.potential K).length + (P.potential K).highGrad / (P.potential K).youngStrain) else 0)
      + creditVelDemand D R K ι p
      ≤ (R.entryCharges K ι).velCharge p

def pairWeightOf {V : Type} (x : V ⊕ (Fin k ⊕ Fin k) → ℂ) : Fin k ⊕ Fin k → ℂ
  | .inl i => x (Sum.inr (Sum.inl i))
  | .inr i => 2 * x (Sum.inr (Sum.inr i))

def pairingProfile (K : Fin D.mesh.count) (w : Fin k ⊕ Fin k → ℂ) (ι : ℤ × ℤ) (p : ℝ × ℝ) : Fin 3 → Fin 3 → ℂ :=
  fun a b => ∑ g, w g * R.pairProfile K g ι p a b

def pairingExact (K : Fin D.mesh.count) (Q : PairingData k) (x : CellVars D R K → ℂ) : ℝ :=
  ∑ ι : D.mesh.resolved K, (if ι.1 ∈ R.pairLabels then ∫ p in (D.mesh.box K).rect, p.1 *
      (∑ a : Fin 3, ∑ b : Fin 3, lowGrad D R K ι x p a b
        * (starRingEnd ℂ) (pairingProfile D R K (pairWeightOf x) ι.1 p a b)).re else 0)
    - ∑ ι ∈ Q.gammaModes, Coupling.quadForm (Q.gammaGram ι) (pairWeightOf x) / (4 * Q.gammaWeight ι)

structure PairingConditions (A : AssemblyEntry D R) (Q : Fin D.mesh.count → PairingData k) (S : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop) : Prop where
  mesh_valid : IsCellMesh D.mesh
  cell_conditions : CellCalculusConditions D R
  kept_le : ∀ K (x : CellVars D R K → ℂ), S K x → quadFormValue (A.blocks K).pairingKept x ≤ pairingExact D R K (Q K) x
  source_eq : ∀ K, ∀ ι ∈ D.mesh.band K, ∀ (x : CellVars D R K → ℂ), S K x → ∀ p, ι ∈ R.pairLabels →
    linearField ((A.blocks K).pairingSource ι) x p
      = pairVec (fun a b => (1 / 2 : ℂ) * pairingProfile D R K (pairWeightOf x) ι p a b) 0
  source_zero : ∀ K, ∀ ι ∈ D.mesh.band K, ι ∉ R.pairLabels → ∀ (x : CellVars D R K → ℂ), S K x → ∀ p,
    linearField ((A.blocks K).pairingSource ι) x p = 0
  gamma_resolved : ∀ K, ∀ ι ∈ D.mesh.resolved K, ι ∈ R.pairLabels →
    (∃ g a b, ¬ (fun p => R.pairProfile K g ι p a b) =ᵐ[volume.restrict (D.mesh.box K).rect] 0) → ι ∈ (Q K).gammaModes ∧
    0 < (Q K).gammaWeight ι ∧ (Q K).gammaWeight ι ≤ (A.blocks K).pairingStrainCost ι ∧
    ∀ w : Fin k ⊕ Fin k → ℝ, ∑ a : Fin 3, ∑ b : Fin 3, (D.mesh.box K).tailNormSq ((R.layouts K).layout ι).degCoef
        (fun p => ((CellScalars.rHat (D.mesh.box K) p : ℝ) : ℂ) * pairingProfile D R K (fun g => (w g : ℂ)) ι p a b)
      ≤ Coupling.quadForm ((Q K).gammaGram ι) (fun g => (w g : ℂ))
  gamma_other : ∀ K ι, ι ∈ R.pairLabels → ι ∉ D.mesh.resolved K → ι ∉ D.mesh.band K →
    (∃ g a b, ¬ (fun p => R.pairProfile K g ι p a b) =ᵐ[volume.restrict (D.mesh.box K).rect] 0) →
    ι ∈ (Q K).gammaModes ∧ ι ∈ (A.blocks K).leakModes ∧ 0 < (Q K).gammaWeight ι ∧
    (Q K).gammaWeight ι ≤ (A.blocks K).leakStrain ι ∧
    ∀ w : Fin k ⊕ Fin k → ℝ, ∫ p in (D.mesh.box K).rect, p.1 * ∑ a : Fin 3, ∑ b : Fin 3,
        ‖pairingProfile D R K (fun g => (w g : ℂ)) ι p a b‖ ^ 2 ≤ Coupling.quadForm ((Q K).gammaGram ι) (fun g => (w g : ℂ))
  gamma_gram : ∀ K, ∀ ι ∈ (Q K).gammaModes, 0 < (Q K).gammaWeight ι ∧
    ∀ w : Fin k ⊕ Fin k → ℝ, 0 ≤ Coupling.quadForm ((Q K).gammaGram ι) (fun g => (w g : ℂ))
  leak_nonneg : ∀ K ι, 0 ≤ (A.blocks K).leakStrain ι
  cost_nonneg : ∀ K ι, 0 ≤ (A.blocks K).pairingStrainCost ι

end PotentialPairing

section RowFunctionals

variable {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)

def rowTestPoly {V : Type} (K : Fin D.mesh.count) (B : CellBlocks V) (i : Fin B.rowCount) : Fin 3 → CellPoly :=
  fun c => D.rows.testField K (B.rowLabel i) (B.rowTest i) c

def modelVelocity (K : Fin D.mesh.count) (α : ℤ × ℤ) (p : ℝ × ℝ) : Fin 3 → ℂ :=
  fun a => D.model.velocity.planeValue D.mesh.box K α a p

def modelVorticity (K : Fin D.mesh.count) (α : ℤ × ℤ) (p : ℝ × ℝ) : Fin 3 → ℂ :=
  fun a => D.model.vorticity.planeValue D.mesh.box K α a p

def crossTest (Wα Ωα φ : Fin 3 → ℂ) : Fin 12 → ℂ :=
  pairVec (fun a b => (starRingEnd ℂ) (∑ i : Fin 3, (alternatingSymbol i b a : ℂ) *
      ∑ j : Fin 3, ∑ l : Fin 3, (alternatingSymbol i j l : ℂ) * Wα j * (starRingEnd ℂ) (φ l)))
    (fun a => (starRingEnd ℂ) (∑ j : Fin 3, ∑ l : Fin 3, (alternatingSymbol a j l : ℂ) * (starRingEnd ℂ) (φ j) * Ωα l))

def rowCrossTest {V : Type} (K : Fin D.mesh.count) (B : CellBlocks V) (i : Fin B.rowCount) (ι' : ℤ × ℤ)
    (p : ℝ × ℝ) : Fin 12 → ℂ :=
  crossTest (modelVelocity D K (B.rowLabel i - ι') p) (modelVorticity D K (B.rowLabel i - ι') p)
    (fun c => (rowTestPoly D K B i c).eval (D.mesh.box K) p)

def actuatorRow (K : Fin D.mesh.count) (ι : ℤ × ℤ) (φ : Fin 3 → CellPoly) (b : ℝ → Space → Space) : ℂ :=
  ∫ p in (D.mesh.box K).rect, (p.1 : ℂ) * ∑ c : Fin 3,
    labelVel D.azimuthOrder ι b p c * (starRingEnd ℂ) ((φ c).eval (D.mesh.box K) p)

def deactSources {W : Type} (K : Fin D.mesh.count) (P : PotentialData W) : Finset (ℤ × ℤ) :=
  ((D.mesh.tested K ×ˢ P.harmonicLabels).image (fun x => x.1 - x.2)).filter
    (fun ι => ι ∉ D.mesh.resolved K ∧ ι ∉ D.mesh.band K)

def activeGroups {V : Type} (P : PotentialData V) (ℓ : ℤ × ℤ) : Finset (Fin P.groupCount) :=
  Finset.univ.filter (fun j => ∃ ι' ∈ P.rowPartners j, ℓ - ι' ∈ P.groupHarmonics j)

open Classical in
def longRowCost {V : Type} (K : Fin D.mesh.count) (B : CellBlocks V) (ι : ℤ × ℤ) : ℝ :=
  if (R.long K).IsLowLabel ι then B.longLowCost else B.longHighCost

open Classical in
def longSourceCost {V : Type} (K : Fin D.mesh.count) (B : CellBlocks V) (ι : ℤ × ℤ) : ℝ :=
  if (R.long K).IsLowLabel ι then B.longHighCost else B.longLowCost + B.longHighCost

open Classical in
def longRowTerm {V : Type} (K : Fin D.mesh.count) (B : CellBlocks V) (ι : ℤ × ℤ) : ℝ :=
  if (R.long K).errVelocity = 0 ∧ (R.long K).errVorticity = 0 then 0 else 1 / longRowCost D R K B ι

structure RowFunctionalConditions (A : AssemblyEntry D R) (P : CouplingEntries D R) (S : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop) : Prop where
  cell_conditions : CellCalculusConditions D R
  row_map : ∀ K i (x : CellVars D R K → ℂ), S K x → ((A.blocks K).rowMap *ᵥ x) i
    = (∑ ι : D.mesh.resolved K, if ι.1 = (A.blocks K).rowLabel i then
          ∑ d, ownRowVector ((R.layouts K).layout ι.1) (labelAzimuth D.azimuthOrder ι.1 : ℝ)
            (2 * Real.pi * (labelTime ι.1 : ℝ) * D.model.periodInverse) (rowTestPoly D K (A.blocks K) i) d
            * restrictData D R K ι x d
        else 0)
      + ∑ ι' : D.mesh.resolved K, ∑ d, couplingRowVector ((R.layouts K).layout ι'.1)
          (modelVelocity D K ((A.blocks K).rowLabel i - ι'.1)) (modelVorticity D K ((A.blocks K).rowLabel i - ι'.1))
          (rowTestPoly D K (A.blocks K) i) d * restrictData D R K ι' x d
      + ∑ l, x (Sum.inr (Sum.inl l)) * actuatorRow D K ((A.blocks K).rowLabel i) (rowTestPoly D K (A.blocks K) i)
          ((A.blocks K).actuatorModel (l : ℕ))
  row_band : ∀ K i, ∀ ι' ∈ D.mesh.band K, ∀ p ∈ (D.mesh.box K).rect,
    (A.blocks K).rowBand i ι' p = rowCrossTest D K (A.blocks K) i ι' p
  row_tail : ∀ K i, ∀ ι' ∈ D.mesh.resolved K, ∀ p ∈ (D.mesh.box K).rect, ∀ j : Fin 12,
    (A.blocks K).rowTailTest i ι' p j
      = ((CellScalars.rHat (D.mesh.box K) p : ℝ) : ℂ) * rowCrossTest D K (A.blocks K) i ι' p j
        - (D.mesh.box K).proj (if j.val < 9 then ((R.layouts K).layout ι').degCoef
              else ((R.layouts K).layout ι').degCoef - 1)
            (if j.val < 9 then ((R.layouts K).layout ι').degCoef else ((R.layouts K).layout ι').degCoef - 1)
            (fun p' => ((CellScalars.rHat (D.mesh.box K) p' : ℝ) : ℂ) * rowCrossTest D K (A.blocks K) i ι' p' j) p
  partners_leak : ∀ K g, (P.potential K).rowPartners g ⊆ (A.blocks K).leakModes
  leak_curl : ∀ K ι, ι ∈ (A.blocks K).leakModes →
    2 * (A.blocks K).deactCost *
        ∑ g, (if ι ∈ (P.potential K).rowPartners g then (P.potential K).groupVel g ^ 2 else 0)
      + (if ∃ ι₀ ∈ D.mesh.tested K, ι₀ - ι ∈ (P.potential K).harmonicLabels then 2 * (A.blocks K).errorCost * ((D.modelErrors K).velocity + (D.modelErrors K).velocityHigh) ^ 2
        + 2 * ((A.blocks K).longLowCost + (A.blocks K).longHighCost) * (R.long K).errVelocity ^ 2 else 0)
      ≤ (A.blocks K).leakCurl ι
  leak_vel : ∀ K ι, ι ∈ (A.blocks K).leakModes →
    2 * (A.blocks K).deactCost *
        ∑ g, (if ι ∈ (P.potential K).rowPartners g then (P.potential K).groupCurl g ^ 2 else 0)
      + (if ∃ ι₀ ∈ D.mesh.tested K, ι₀ - ι ∈ (P.potential K).harmonicLabels then 2 * (A.blocks K).errorCost * ((D.modelErrors K).vorticity + (D.modelErrors K).vorticityHigh) ^ 2
        + 2 * ((A.blocks K).longLowCost + (A.blocks K).longHighCost) * (R.long K).errVorticity ^ 2 else 0)
      ≤ (A.blocks K).leakVel ι
  tests_valid : ∀ K i,
    IsTestSolenoidal (D.mesh.box K) (labelAzimuth D.azimuthOrder ((A.blocks K).rowLabel i) : ℝ) (rowTestPoly D K (A.blocks K) i) ∧
    IsAxisRegularTest (D.mesh.box K) (labelAzimuth D.azimuthOrder ((A.blocks K).rowLabel i) : ℝ) (rowTestPoly D K (A.blocks K) i) ∧
    IsTestOfShape (D.mesh.box K) ((R.layouts K).layout ((A.blocks K).rowLabel i)).degSide (rowTestPoly D K (A.blocks K) i) ∧
    ((R.layouts K).layout ((A.blocks K).rowLabel i)).degSide + 2 ≤ ((R.layouts K).layout ((A.blocks K).rowLabel i)).degCoef ∧
    IsPressureSegmentation ((R.layouts K).layout ((A.blocks K).rowLabel i))
  rows_groups_cover : ∀ K, ∀ ι ∈ D.mesh.tested K, ∀ ι', ι' ∉ D.mesh.resolved K → ι' ∉ D.mesh.band K →
    ι - ι' ∈ modelLabels D K → ∃ g, ι' ∈ (P.potential K).rowPartners g ∧ ι - ι' ∈ (P.potential K).groupHarmonics g
  sources_leak : ∀ K, deactSources D K (P.potential K) ⊆ (A.blocks K).leakModes
  actuator_pos : ∀ K, 0 < (A.blocks K).actuatorCost ∧ 0 ≤ (A.blocks K).actuatorErr
  actuator_kappa : ∀ K, (A.blocks K).actuatorCost * (A.blocks K).actuatorErr ≤ (A.blocks K).rowKappaCost
  actuator_err : ∀ K, ∑ ι ∈ (A.blocks K).actuatorRows, ∫ p in (D.mesh.box K).rect, p.1 * ∑ l, ∑ c : Fin 3,
      ‖labelVel D.azimuthOrder ι (D.cert.actuator l) p c - labelVel D.azimuthOrder ι ((A.blocks K).actuatorModel (l : ℕ)) p c‖ ^ 2
    ≤ (A.blocks K).actuatorErr
  actuator_model_regular : ∀ K l ι c,
    AEStronglyMeasurable (fun p => labelVel D.azimuthOrder ι ((A.blocks K).actuatorModel l) p c)
      (volume.restrict (D.mesh.box K).rect) ∧
    IntegrableOn (fun p => p.1 * ‖labelVel D.azimuthOrder ι ((A.blocks K).actuatorModel l) p c‖ ^ 2) (D.mesh.box K).rect
  actuator_off_rows : ∀ K i, (A.blocks K).rowLabel i ∉ (A.blocks K).actuatorRows → ∀ l,
    actuatorRow D K ((A.blocks K).rowLabel i) (rowTestPoly D K (A.blocks K) i) (D.cert.actuator l)
      = actuatorRow D K ((A.blocks K).rowLabel i) (rowTestPoly D K (A.blocks K) i) ((A.blocks K).actuatorModel (l : ℕ))
  pair_slack_pos : ∀ K, ∀ ι ∈ R.pairSlackLabels K, 0 < R.pairSlackWeight K ι
  box_strain_pair : ∀ K, ∀ ι ∈ D.mesh.resolved K, ι ∈ R.pairSlackLabels K →
    R.pairSlackWeight K ι ≤ (R.leaves K).boxStrain ι
  costs_pos : ∀ K, 0 < (A.blocks K).errorCost ∧ 0 < (A.blocks K).deactCost ∧ 0 < (A.blocks K).longLowCost ∧
    0 < (A.blocks K).longHighCost ∧ ∀ ι ∈ D.mesh.tested K, 0 < (A.blocks K).freqCost ι
  leak_budget : ∀ K, ∀ ι ∈ D.mesh.tested K, (A.blocks K).leakWeight ι *
      (1 / (A.blocks K).errorCost + (if labelTime ι = 0 then 0 else 1 / (A.blocks K).freqCost ι)
        + ((activeGroups (P.potential K) ι).card : ℝ) / (A.blocks K).deactCost
        + longRowTerm D R K (A.blocks K) ι
        + (if ι ∈ (A.blocks K).actuatorRows then 1 / (A.blocks K).actuatorCost else 0)) ≤ 1
  box_curl_rows : ∀ K, ∀ ι ∈ D.mesh.resolved K,
    2 * (A.blocks K).errorCost * ((D.modelErrors K).velocity + (D.modelErrors K).velocityHigh) ^ 2
        + 2 * longSourceCost D R K (A.blocks K) ι * (R.long K).errVelocity ^ 2 ≤ (R.leaves K).boxCurl ι
  box_velocity_rows : ∀ K, ∀ ι ∈ D.mesh.resolved K,
    2 * (A.blocks K).errorCost * ((D.modelErrors K).vorticity + (D.modelErrors K).vorticityHigh) ^ 2
      + 2 * longSourceCost D R K (A.blocks K) ι * (R.long K).errVorticity ^ 2
      + (if ι ∈ D.mesh.tested K then (A.blocks K).freqCost ι
          * (2 * Real.pi * (labelTime ι : ℝ) * (D.modelErrors K).periodInverse) ^ 2 else 0)
      ≤ (R.leaves K).boxVelocity ι
  band_allowance_rows : ∀ K, ∀ ι ∈ D.mesh.band K,
    2 * (A.blocks K).errorCost * ((D.modelErrors K).velocity + (D.modelErrors K).velocityHigh) ^ 2
        + 2 * longSourceCost D R K (A.blocks K) ι * (R.long K).errVelocity ^ 2
      ≤ (A.blocks K).bandCurlAllowance ι ∧
    2 * (A.blocks K).errorCost * ((D.modelErrors K).vorticity + (D.modelErrors K).vorticityHigh) ^ 2
        + 2 * longSourceCost D R K (A.blocks K) ι * (R.long K).errVorticity ^ 2
      ≤ (A.blocks K).bandVelAllowance ι
  group_velocity : ∀ K g, ∀ p ∈ (D.mesh.box K).rect, ∀ σ θ : ℝ,
    cnormSq (fun a => ∑ α ∈ (P.potential K).groupHarmonics g,
        labelPhase D.azimuthOrder α σ θ * modelVelocity D K α p a)
      ≤ (P.potential K).groupVel g ^ 2
  group_curl : ∀ K g, ∀ p ∈ (D.mesh.box K).rect, ∀ σ θ : ℝ,
    cnormSq (fun a => ∑ α ∈ (P.potential K).groupHarmonics g,
        labelPhase D.azimuthOrder α σ θ * modelVorticity D K α p a)
      ≤ (P.potential K).groupCurl g ^ 2
  period_box : ∀ q ∈ D.cert.params, ∀ K,
    |1 / D.cert.period q - D.model.periodInverse| ≤ (D.modelErrors K).periodInverse

end RowFunctionals

section Pressure

open SteadyCert

end Pressure

section OffModes

variable {k : ℕ} {C : Type} {nE nM : ℕ}

structure OffModeCover (D : CellLayerData k C nE nM) where
  count : ℕ
  conditions : Fin count → TailBand.OffModeCondition C nE nM
  choose : Fin D.mesh.count → ℤ × ℤ → Finset (Fin count)

structure IsOffModeCover (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (O : OffModeCover D) : Prop where
  valid : ∀ q ∈ D.cert.params, ∀ K, ∀ ι ∉ D.mesh.resolved K, ∀ j ∈ O.choose K ι,
    TailBand.IsOffModeCondition (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn (D.charges (some K))
      D.azimuthOrder (O.conditions j)
  mode_mem : ∀ K, ∀ ι ∉ D.mesh.resolved K, ∀ j ∈ O.choose K ι, ι ∈ (O.conditions j).modes
  region_sup : ∀ K, ∀ ι ∉ D.mesh.resolved K, (D.mesh.box K).rect ∩ halfPlane ⊆ ⋃ j ∈ O.choose K ι, (O.conditions j).region
  charges_le : ∀ K, ∀ ι ∉ D.mesh.resolved K, ∀ j ∈ O.choose K ι, ∀ p ∈ (D.mesh.box K).rect ∩ (O.conditions j).region,
    (R.entryCharges K ι).curlCharge p ≤ (O.conditions j).charges.curlCharge p ∧
    (R.entryCharges K ι).gradCharge p ≤ (O.conditions j).charges.gradCharge p ∧
    (R.entryCharges K ι).velCharge p ≤ (O.conditions j).charges.velCharge p ∧
    (R.entryCharges K ι).stretchConst = (O.conditions j).charges.stretchConst

structure ExteriorCover (C : Type) (nE nM : ℕ) where
  rayCount : ℕ
  rayConditions : Fin rayCount → TailBand.ExteriorCondition C nE nM
  pointCount : ℕ
  pointConditions : Fin pointCount → TailBand.OffModeCondition C nE nM
  parts : ℤ × ℤ → Finset (Fin rayCount ⊕ Fin pointCount)
  charges : TailBand.EntryCharges

def ExteriorCover.region {C : Type} {nE nM : ℕ} (X : ExteriorCover C nE nM) :
    Fin X.rayCount ⊕ Fin X.pointCount → Set (ℝ × ℝ)
  | .inl i => (X.rayConditions i).region
  | .inr j => (X.pointConditions j).region

def ExteriorCover.modes {C : Type} {nE nM : ℕ} (X : ExteriorCover C nE nM) :
    Fin X.rayCount ⊕ Fin X.pointCount → Set (ℤ × ℤ)
  | .inl i => (X.rayConditions i).modes
  | .inr j => (X.pointConditions j).modes

structure IsExteriorCover (D : CellLayerData k C nE nM) (X : ExteriorCover C nE nM) : Prop where
  ray_valid : ∀ q ∈ D.cert.params, ∀ i, TailBand.IsExteriorCondition (D.pieces q) (D.cert.period q) (D.bounds q)
    D.cert.weightFn (D.charges none) D.azimuthOrder (X.rayConditions i)
  point_valid : ∀ q ∈ D.cert.params, ∀ j, TailBand.IsOffModeCondition (D.pieces q) (D.cert.period q) (D.bounds q)
    D.cert.weightFn (D.charges none) D.azimuthOrder (X.pointConditions j)
  ray_charges : ∀ i, (X.rayConditions i).charges = X.charges
  point_charges : ∀ j, (X.pointConditions j).charges = X.charges
  mode_mem : ∀ ι, ∀ a ∈ X.parts ι, ι ∈ X.modes a
  charges_cover : X.charges.Covers (D.charges none) Set.univ (D.mesh.exterior ∩ halfPlane)
  charges_nonneg : ∀ p, 0 ≤ X.charges.curlCharge p ∧ 0 ≤ X.charges.gradCharge p ∧ 0 ≤ X.charges.velCharge p
  covers : ∀ ι, D.mesh.exterior ∩ halfPlane ⊆ ⋃ a ∈ X.parts ι, X.region a
  apart : ∀ ι, ∀ a ∈ X.parts ι, ∀ b ∈ X.parts ι, a ≠ b → volume (X.region a ∩ X.region b) = 0
  in_exterior : ∀ ι, ∀ a ∈ X.parts ι, X.region a ⊆ D.mesh.exterior ∩ halfPlane
  region_measurable : ∀ a, MeasurableSet (X.region a)
  charges_measurable : Measurable X.charges.curlCharge ∧ Measurable X.charges.gradCharge ∧ Measurable X.charges.velCharge ∧
    ∀ ι, Measurable ((D.charges none).curl ι) ∧ Measurable ((D.charges none).product ι) ∧
      Measurable ((D.charges none).gradient ι) ∧ Measurable ((D.charges none).length ι)
  charges_bounded : ∃ c : ℝ, ∀ p ∈ D.mesh.exterior ∩ halfPlane, |X.charges.curlCharge p| ≤ c ∧
    |X.charges.gradCharge p| ≤ c ∧ |X.charges.velCharge p| ≤ c ∧ |X.charges.stretchConst| ≤ c ∧
    ∀ ι, |(D.charges none).curl ι p| ≤ c ∧ |(D.charges none).product ι p| ≤ c ∧ |(D.charges none).gradient ι p| ≤ c ∧
      (D.charges none).gradient ι p * (D.charges none).length ι p ≤ c ∧
      (D.charges none).gradient ι p * ((D.charges none).length ι p)⁻¹ ≤ c

end OffModes

section Tree

variable {k : ℕ} {C : Type} {nE nM : ℕ}

open CellCert.CellCoordinates

def keyWithMode (m : ℤ) : SkeletonKey → SkeletonKey
  | .velocity _ r l lo hi t a d => .velocity m r l lo hi t a d
  | .gradient _ r l lo hi t a d => .gradient m r l lo hi t a d
  | .pressure _ r l lo hi t d => .pressure m r l lo hi t d
  | .corner _ p a => .corner m p a
  | .stream p => .stream p
  | .private_ => .private_

def keyOnPlane : SkeletonKey → Prop
  | .velocity _ r l _ _ _ _ _ => r = false ∧ l = 0
  | .gradient _ r l _ _ _ _ _ => r = false ∧ l = 0
  | .pressure _ r l _ _ _ _ => r = false ∧ l = 0
  | .corner _ p _ => p.2 = 0
  | .stream p => p.2 = 0
  | .private_ => False

def keyFlipSign : SkeletonKey → ℝ
  | .velocity _ _ _ _ _ _ a _ => frameSign a
  | .gradient _ _ _ _ _ _ a _ => -frameSign a
  | .pressure _ _ _ _ _ _ _ => 1
  | .corner _ _ a => frameSign a
  | .stream _ => frameSign 2
  | .private_ => 0

def sideKeyGeom : SkeletonKey → Option (Bool × ℝ × ℝ × ℝ × (ℕ → ℕ → ℝ) × ℕ)
  | .velocity _ r l lo hi t _ d => some (r, l, lo, hi, t, d)
  | .gradient _ r l lo hi t _ d => some (r, l, lo, hi, t, d)
  | .pressure _ r l lo hi t d => some (r, l, lo, hi, t, d)
  | _ => none

def retileKey (lo hi : ℝ) (t : ℕ → ℕ → ℝ) (i : ℕ) : SkeletonKey → SkeletonKey
  | .velocity n r l _ _ _ a _ => .velocity n r l lo hi t a i
  | .gradient n r l _ _ _ a _ => .gradient n r l lo hi t a i
  | .pressure n r l _ _ _ _ => .pressure n r l lo hi t i
  | key => key

def presUnitMoment (L : CellLayout) : L.Datum → ℂ
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) =>
      (L.presSegment i.2.1).moment true (fun p => presMode L.order (i.1 : ℤ) (fun _ => 1) p.1 p.2) (fun _ => 0) (fun _ => 0) i.2.2
  | _ => 0

def headUnit (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (K : Fin D.mesh.count) (ι : ℤ × ℤ) :
    CellVars D R K → ℂ
  | Sum.inl (Sum.inl d) => if d.1.1 = ι then presUnitMoment ((R.layouts K).layout d.1.1) d.2 else 0
  | _ => 0

def keyVelNormal : SkeletonKey → Prop
  | .velocity n r _ _ _ _ a _ => n = 0 ∧ a = (if r then 0 else 2)
  | _ => False

def ConjDatum (L L' : CellLayout) : L.Datum → L'.Datum → Prop
  | Sum.inl i, Sum.inl i' =>
      L.box = L'.box ∧ L.bases = L'.bases ∧ (i'.1 : ℤ) = -(i.1 : ℤ) ∧ i.2.1 = i'.2.1 ∧ i.2.2.1 = i'.2.2.1 ∧
        (i.2.2.2.1 : ℕ) = i'.2.2.2.1 ∧ (i.2.2.2.2 : ℕ) = i'.2.2.2.2
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inl i') =>
      L.box = L'.box ∧ L.bases = L'.bases ∧ (i'.1 : ℤ) = -(i.1 : ℤ) ∧ i.2.1 = i'.2.1 ∧
        (i.2.2.1 : ℕ) = i'.2.2.1 ∧ (i.2.2.2 : ℕ) = i'.2.2.2
  | Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inr (Sum.inl i')) =>
      (i'.1 : ℤ) = -(i.1 : ℤ) ∧ L.segment i.2.1 = L'.segment i'.2.1 ∧ i.2.2.1 = i'.2.2.1 ∧ (i.2.2.2 : ℕ) = i'.2.2.2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))), Sum.inr (Sum.inr (Sum.inr (Sum.inl i'))) =>
      (i'.1 : ℤ) = -(i.1 : ℤ) ∧ L.segment i.2.1 = L'.segment i'.2.1 ∧ i.2.2.1 = i'.2.2.1 ∧ (i.2.2.2 : ℕ) = i'.2.2.2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))), Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i')))) =>
      (i'.1 : ℤ) = -(i.1 : ℤ) ∧ L.presSegment i.2.1 = L'.presSegment i'.2.1 ∧ (i.2.2 : ℕ) = i'.2.2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))),
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i'))))) =>
      (i'.1 : ℤ) = -(i.1 : ℤ) ∧ L.corner i.2.1 = L'.corner i'.2.1 ∧ L.cornerOther i.2.1 = L'.cornerOther i'.2.1 ∧
        i.2.2 = i'.2.2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl c)))))),
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl c')))))) =>
      L.corner c = L'.corner c' ∧ L.cornerOther c = L'.cornerOther c'
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))),
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i')))))) =>
      L.box = L'.box ∧ L.bases = L'.bases ∧ (i'.1 : ℤ) = -(i.1 : ℤ) ∧ i.2.1 = i'.2.1 ∧ i.2.2.1 = i'.2.2.1 ∧
        (i.2.2.2 : ℕ) = i'.2.2.2
  | _, _ => False

def streamEnds (S : FaceSegment) (e : Fin 2) : ℝ × ℝ :=
  if S.radial then (S.level, if e = 0 then S.lo else S.hi) else (if e = 0 then S.lo else S.hi, S.level)

structure KeyEvaluation where
  label : ℤ × ℤ
  conj : Bool
  sign : ℝ

def IsKeyEvaluation (ι : ℤ × ℤ) (key : SkeletonKey) (w : KeyEvaluation) : Prop :=
  (w.label = ι ∧ w.conj = false ∧ w.sign = 1) ∨ (w.label = -ι ∧ w.conj = true ∧ w.sign = 1) ∨
    (w.label = labelFlip ι ∧ w.conj = false ∧ keyOnPlane key ∧ w.sign = keyFlipSign key) ∨
    (w.label = -labelFlip ι ∧ w.conj = true ∧ keyOnPlane key ∧ w.sign = keyFlipSign key)

def IsKeyVar {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} (T : TreeEntry D R) (ι : ℤ × ℤ)
    (key : SkeletonKey) (imag : Bool) (a : T.Slaved) : Prop :=
  T.evalCell a = none ∧ T.evalKappa a = none ∧ T.skelKey a = some (ι, key) ∧ T.evalImag a = imag

def PartBound {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} (T : TreeEntry D R) (ι : ℤ × ℤ)
    (key : SkeletonKey) (imag : Bool) : Option T.Slaved → Prop
  | some a => IsKeyVar T ι key imag a
  | none => T.KeyPartOmitted ι key imag ∨ ∃ p : ℝ × ℝ, key = .stream p ∧ p.1 = 0

open Classical in
def partVec {S : Type} (re im : Option S) (conj : Bool) : S → ℂ :=
  fun a => (if re = some a then 1 else 0) + (if im = some a then (if conj then -Complex.I else Complex.I) else 0)

structure SplitChoice {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} (T : TreeEntry D R) where
  evaluation : KeyEvaluation
  tiles : ℕ
  tlo : Fin tiles → ℝ
  thi : Fin tiles → ℝ
  ttest : Fin tiles → ℕ → ℕ → ℝ
  tdeg : ℕ
  coef : Fin tiles → ℕ → ℝ
  re : Fin tiles → ℕ → Option T.Slaved
  im : Fin tiles → ℕ → Option T.Slaved
  flux : Fin tiles → Bool
  fre : Fin tiles → Fin 2 → Option T.Slaved
  fim : Fin tiles → Fin 2 → Option T.Slaved

structure FluxChoice {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} (T : TreeEntry D R) where
  evaluation : KeyEvaluation
  endRe : Fin 2 → Option T.Slaved
  endIm : Fin 2 → Option T.Slaved

inductive RowReason {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} (T : TreeEntry D R)
    (K : Fin D.mesh.count) (d : CellVar D.mesh K (R.layouts K)) where
  | key (evaluation : KeyEvaluation) (re im : Option T.Slaved)
  | split (w : SplitChoice T)
  | flux (w : FluxChoice T)
  | derived (rows : Finset ((R.layouts K).layout d.1.1).RelIndex) (mult : ((R.layouts K).layout d.1.1).RelIndex → ℂ)
  | normal (pcoef : ℕ → ℝ) (pdeg : ℕ)
  | leaf (conj : Bool) (source : CellVar D.mesh K (R.layouts K)) (re im : Option T.Slaved)
  | unused

def RowReason.IsUnused {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R}
    {K : Fin D.mesh.count} {d : CellVar D.mesh K (R.layouts K)} : RowReason T K d → Prop
  | .unused => True
  | _ => False

structure RowEntry (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (T : TreeEntry D R) where
  rowVars : (K : Fin D.mesh.count) → CellVar D.mesh K (R.layouts K) → Finset T.Slaved
  rowCoef : (K : Fin D.mesh.count) → CellVar D.mesh K (R.layouts K) → T.Slaved → ℂ
  rank : (K : Fin D.mesh.count) → CellVar D.mesh K (R.layouts K) → ℕ
  reason : (K : Fin D.mesh.count) → (d : CellVar D.mesh K (R.layouts K)) → RowReason T K d
  kappa : Fin k → T.Slaved
  zeta : Fin k → T.Free
  portRe : ℕ → T.Free
  portIm : ℕ → Option T.Free
  portConj : ℕ → Bool

namespace RowEntry

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R} (W : RowEntry D R T)

open Classical in
def rowVec (K : Fin D.mesh.count) (d : CellVar D.mesh K (R.layouts K)) : T.Slaved → ℂ :=
  fun a => if a ∈ W.rowVars K d then W.rowCoef K d a else 0

def rowValue (K : Fin D.mesh.count) (d : CellVar D.mesh K (R.layouts K)) (f : T.Slaved → ℝ) : ℂ :=
  ∑ a ∈ W.rowVars K d, W.rowCoef K d a * (f a : ℂ)

open Classical in
def rowEmbed (K : Fin D.mesh.count) : Matrix (CellVars D R K) (T.Slaved ⊕ T.Free) ℂ :=
  fun i v => match i, v with
  | Sum.inl (Sum.inl d), Sum.inl a => W.rowVec K d a
  | Sum.inl (Sum.inr j), Sum.inr f =>
      (if f = W.portRe (R.portKey K j) then 1 else 0)
        + (if W.portIm (R.portKey K j) = some f then (if W.portConj (R.portKey K j) then -Complex.I else Complex.I) else 0)
  | Sum.inr (Sum.inl i), Sum.inl a => if a = W.kappa i then 1 else 0
  | Sum.inr (Sum.inr i), Sum.inr f => if f = W.zeta i then 1 else 0
  | _, _ => 0

def KeyRow (K : Fin D.mesh.count) (d : CellVar D.mesh K (R.layouts K)) (rd : KeyEvaluation) (re im : Option T.Slaved) :
    Prop :=
  keyOf ((R.layouts K).layout d.1.1) d.2 ≠ .private_ ∧
  IsKeyEvaluation d.1.1 (keyOf ((R.layouts K).layout d.1.1) d.2) rd ∧
  PartBound T rd.label (keyWithMode rd.label.1 (keyOf ((R.layouts K).layout d.1.1) d.2)) false re ∧
  PartBound T rd.label (keyWithMode rd.label.1 (keyOf ((R.layouts K).layout d.1.1) d.2)) true im ∧
  W.rowVec K d = (rd.sign : ℂ) • partVec re im rd.conj

def tileSeg (rad : Bool) (lev : ℝ) (w : SplitChoice T) (j : Fin w.tiles) : FaceSegment :=
  keySeg rad lev (w.tlo j) (w.thi j) (w.ttest j)

def tileFlux (rad : Bool) (lev : ℝ) (w : SplitChoice T) (j : Fin w.tiles) : T.Slaved → ℂ :=
  if rad then
    ((-(w.ttest j 0 0 / lev) : ℝ) : ℂ) •
      (partVec (w.fre j 1) (w.fim j 1) w.evaluation.conj - partVec (w.fre j 0) (w.fim j 0) w.evaluation.conj)
  else
    ((w.ttest j 0 0 / w.ttest j 1 0 : ℝ) : ℂ) •
      (partVec (w.re j 1) (w.im j 1) w.evaluation.conj
        - ((w.ttest j 1 1 : ℝ) : ℂ) •
          (partVec (w.fre j 1) (w.fim j 1) w.evaluation.conj - partVec (w.fre j 0) (w.fim j 0) w.evaluation.conj))

def tileVec (rad : Bool) (lev : ℝ) (w : SplitChoice T) (j : Fin w.tiles) (i : ℕ) : T.Slaved → ℂ :=
  if w.flux j = true ∧ i = 0 then tileFlux rad lev w j else partVec (w.re j i) (w.im j i) w.evaluation.conj

def SplitRow (K : Fin D.mesh.count) (d : CellVar D.mesh K (R.layouts K)) (w : SplitChoice T) : Prop :=
  match sideKeyGeom (keyOf ((R.layouts K).layout d.1.1) d.2) with
  | none => False
  | some (rad, lev, lo, hi, t, deg) =>
      IsKeyEvaluation d.1.1 (keyOf ((R.layouts K).layout d.1.1) d.2) w.evaluation ∧ 0 < w.tiles ∧
      ¬ T.gauge.DeletedOmitted d.1.1 (keyOf ((R.layouts K).layout d.1.1) d.2) ∧
      (∀ j, ∀ i ∈ Finset.range (w.tdeg + 1), w.coef j i ≠ 0 →
        ¬ T.gauge.DeletedOmitted w.evaluation.label
          (keyWithMode w.evaluation.label.1 (retileKey (w.tlo j) (w.thi j) (w.ttest j) i (keyOf ((R.layouts K).layout d.1.1) d.2)))) ∧
      (∀ j, w.tlo j < w.thi j) ∧ (∀ j j' : Fin w.tiles, j.val + 1 = j'.val → w.thi j = w.tlo j') ∧
      (∀ j : Fin w.tiles, j.val = 0 → w.tlo j = lo) ∧ (∀ j : Fin w.tiles, j.val + 1 = w.tiles → w.thi j = hi) ∧
      (∀ j (s : ℝ), (keySeg rad lev lo hi t).test deg s
        = ∑ i ∈ Finset.range (w.tdeg + 1), w.coef j i * (tileSeg rad lev w j).test i s) ∧
      (∀ j, ∀ i ∈ Finset.range (w.tdeg + 1), w.coef j i ≠ 0 → ¬ (w.flux j = true ∧ i = 0) →
        PartBound T w.evaluation.label
          (keyWithMode w.evaluation.label.1 (retileKey (w.tlo j) (w.thi j) (w.ttest j) i (keyOf ((R.layouts K).layout d.1.1) d.2)))
          false (w.re j i) ∧
        PartBound T w.evaluation.label
          (keyWithMode w.evaluation.label.1 (retileKey (w.tlo j) (w.thi j) (w.ttest j) i (keyOf ((R.layouts K).layout d.1.1) d.2)))
          true (w.im j i)) ∧
      (∀ j, w.flux j = true →
        keyVelNormal (keyOf ((R.layouts K).layout d.1.1) d.2) ∧ w.evaluation.sign = 1 ∧
        ((w.evaluation.label = d.1.1 ∧ w.evaluation.conj = false) ∨ (w.evaluation.label = -d.1.1 ∧ w.evaluation.conj = true)) ∧
        (∀ e : Fin 2,
          PartBound T w.evaluation.label (.stream (streamEnds (tileSeg rad lev w j) e)) false (w.fre j e) ∧
          PartBound T w.evaluation.label (.stream (streamEnds (tileSeg rad lev w j) e)) true (w.fim j e)) ∧
        (rad = true → lev ≠ 0) ∧
        (rad = false → w.ttest j 1 0 ≠ 0 ∧
          PartBound T w.evaluation.label
            (keyWithMode w.evaluation.label.1 (retileKey (w.tlo j) (w.thi j) (w.ttest j) 1 (keyOf ((R.layouts K).layout d.1.1) d.2)))
            false (w.re j 1) ∧
          PartBound T w.evaluation.label
            (keyWithMode w.evaluation.label.1 (retileKey (w.tlo j) (w.thi j) (w.ttest j) 1 (keyOf ((R.layouts K).layout d.1.1) d.2)))
            true (w.im j 1))) ∧
      W.rowVec K d = (w.evaluation.sign : ℂ) •
        ∑ j, ∑ i ∈ Finset.range (w.tdeg + 1), (w.coef j i : ℂ) • tileVec rad lev w j i

def FluxRow (K : Fin D.mesh.count) (d : CellVar D.mesh K (R.layouts K)) (w : FluxChoice T) : Prop :=
  ((w.evaluation.label = d.1.1 ∧ w.evaluation.conj = false) ∨ (w.evaluation.label = -d.1.1 ∧ w.evaluation.conj = true)) ∧ w.evaluation.sign = 1 ∧
  ∃ (n : ((R.layouts K).layout d.1.1).modes) (s : Fin ((R.layouts K).layout d.1.1).segCount), (n : ℤ) = 0 ∧
    (∀ e : Fin 2,
      PartBound T w.evaluation.label (.stream (streamEnds (((R.layouts K).layout d.1.1).segment s) e)) false (w.endRe e) ∧
      PartBound T w.evaluation.label (.stream (streamEnds (((R.layouts K).layout d.1.1).segment s) e)) true (w.endIm e)) ∧
    ((((R.layouts K).layout d.1.1).segment s).radial = true ∧ d.2 = CellDatum.sideVelocity n s 0 ⟨0, by omega⟩ ∧
        0 < (((R.layouts K).layout d.1.1).segment s).level ∧
        W.rowVec K d = (((-((((R.layouts K).layout d.1.1).segment s).testCoef 0 0
            / (((R.layouts K).layout d.1.1).segment s).level) : ℝ) : ℂ)) •
          (partVec (w.endRe 1) (w.endIm 1) w.evaluation.conj - partVec (w.endRe 0) (w.endIm 0) w.evaluation.conj) ∨
     (((R.layouts K).layout d.1.1).segment s).radial = false ∧ d.2 = CellDatum.sideVelocity n s 2 ⟨0, by omega⟩ ∧
        (((R.layouts K).layout d.1.1).segment s).testCoef 1 0 ≠ 0 ∧
        W.rank K ⟨d.1, CellDatum.sideVelocity n s 2 ⟨1, by omega⟩⟩ < W.rank K d ∧
        ¬ (W.reason K ⟨d.1, CellDatum.sideVelocity n s 2 ⟨1, by omega⟩⟩).IsUnused ∧
        W.rowVec K d = ((((((R.layouts K).layout d.1.1).segment s).testCoef 0 0
            / (((R.layouts K).layout d.1.1).segment s).testCoef 1 0) : ℝ) : ℂ) •
          (W.rowVec K ⟨d.1, CellDatum.sideVelocity n s 2 ⟨1, by omega⟩⟩
            - ((((R.layouts K).layout d.1.1).segment s).testCoef 1 1 : ℂ) •
              (partVec (w.endRe 1) (w.endIm 1) w.evaluation.conj - partVec (w.endRe 0) (w.endIm 0) w.evaluation.conj)))

def relCoef (K : Fin D.mesh.count) (d : CellVar D.mesh K (R.layouts K))
    (rows : Finset ((R.layouts K).layout d.1.1).RelIndex) (mult : ((R.layouts K).layout d.1.1).RelIndex → ℂ)
    (d' : ((R.layouts K).layout d.1.1).Datum) : ℂ :=
  ∑ ρ ∈ rows, mult ρ * ((R.layouts K).layout d.1.1).relationRow ρ d'

open Classical in
def DerivedRow (K : Fin D.mesh.count) (d : CellVar D.mesh K (R.layouts K))
    (rows : Finset ((R.layouts K).layout d.1.1).RelIndex) (mult : ((R.layouts K).layout d.1.1).RelIndex → ℂ) : Prop :=
  relCoef K d rows mult d.2 = 1 ∧
  (∀ d', isPressureDatum ((R.layouts K).layout d.1.1) d' = true → relCoef K d rows mult d' = 0) ∧
  (∀ d', d' ≠ d.2 → relCoef K d rows mult d' ≠ 0 →
    W.rank K ⟨d.1, d'⟩ < W.rank K d ∧ ¬ (W.reason K ⟨d.1, d'⟩).IsUnused) ∧
  W.rowVec K d = -∑ d' ∈ Finset.univ.filter (fun d' => d' ≠ d.2), relCoef K d rows mult d' • W.rowVec K ⟨d.1, d'⟩

def LeafRow (K : Fin D.mesh.count) (d : CellVar D.mesh K (R.layouts K)) (conj : Bool)
    (source : CellVar D.mesh K (R.layouts K)) (re im : Option T.Slaved) : Prop :=
  (conj = false → source = d) ∧
  (conj = true → source.1.1 = -d.1.1 ∧ ConjDatum ((R.layouts K).layout d.1.1) ((R.layouts K).layout source.1.1) d.2 source.2) ∧
  re.isSome = true ∧
  (∀ a, re = some a → T.evalCell a = some ⟨K, source⟩ ∧ T.evalImag a = false) ∧
  (∀ a, im = some a → T.evalCell a = some ⟨K, source⟩ ∧ T.evalImag a = true) ∧
  (im = none → d.1.1 = (0, 0)) ∧
  W.rowVec K d = partVec re im conj

def UnusedRow (K : Fin D.mesh.count) (d : CellVar D.mesh K (R.layouts K)) : Prop :=
  W.rowVec K d = 0 ∧
  (∀ i, R.cellForm K (Sum.inl (Sum.inl d)) i = 0 ∧ R.cellForm K i (Sum.inl (Sum.inl d)) = 0) ∧
  (∀ j e, (⟨R.creditOwner j e, R.creditCoord j e⟩ : Σ K' : Fin D.mesh.count, CellVar D.mesh K' (R.layouts K'))
    ≠ ⟨K, d⟩)

open Classical in
def velRow (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (n : ((R.layouts K).layout ι.1).modes)
    (s : Fin ((R.layouts K).layout ι.1).segCount) (a : Fin 3) (i : ℕ) : T.Slaved → ℂ :=
  if h : i < ((R.layouts K).layout ι.1).degSide + 2 then W.rowVec K ⟨ι, CellDatum.sideVelocity n s a ⟨i, h⟩⟩ else 0

def velReady (K : Fin D.mesh.count) (d : CellVar D.mesh K (R.layouts K)) (n : ((R.layouts K).layout d.1.1).modes)
    (s : Fin ((R.layouts K).layout d.1.1).segCount) (a : Fin 3) (i : ℕ) : Prop :=
  ∃ h : i < ((R.layouts K).layout d.1.1).degSide + 2,
    W.rank K ⟨d.1, CellDatum.sideVelocity n s a ⟨i, h⟩⟩ < W.rank K d ∧
      ¬ (W.reason K ⟨d.1, CellDatum.sideVelocity n s a ⟨i, h⟩⟩).IsUnused

def cornerRow (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (n : ((R.layouts K).layout ι.1).modes)
    (c : Option (Fin ((R.layouts K).layout ι.1).cornerCount)) (a : Fin 3) : T.Slaved → ℂ :=
  match c with
  | none => 0
  | some c => W.rowVec K ⟨ι, CellDatum.cornerVelocity n c a⟩

def cornerReady (K : Fin D.mesh.count) (d : CellVar D.mesh K (R.layouts K)) (n : ((R.layouts K).layout d.1.1).modes)
    (c : Fin ((R.layouts K).layout d.1.1).cornerCount) : Prop :=
  ∀ a : Fin 3, W.rank K ⟨d.1, CellDatum.cornerVelocity n c a⟩ < W.rank K d ∧
    ¬ (W.reason K ⟨d.1, CellDatum.cornerVelocity n c a⟩).IsUnused

def NormalRow (K : Fin D.mesh.count) (d : CellVar D.mesh K (R.layouts K)) (pcoef : ℕ → ℝ) (pdeg : ℕ) : Prop :=
  ∃ (n : ((R.layouts K).layout d.1.1).modes) (s : Fin ((R.layouts K).layout d.1.1).segCount)
    (deg : Fin (((R.layouts K).layout d.1.1).degSide + 1)) (c₀ : Option (Fin ((R.layouts K).layout d.1.1).cornerCount))
    (c₁ : Fin ((R.layouts K).layout d.1.1).cornerCount),
    ((R.layouts K).layout d.1.1).segEnd s 1 = some c₁ ∧
    ((R.layouts K).layout d.1.1).corner c₁ = streamEnds (((R.layouts K).layout d.1.1).segment s) 1 ∧
    W.cornerReady K d n c₁ ∧
    (match c₀ with
      | some c => ((R.layouts K).layout d.1.1).segEnd s 0 = some c ∧
          ((R.layouts K).layout d.1.1).corner c = streamEnds (((R.layouts K).layout d.1.1).segment s) 0 ∧
          W.cornerReady K d n c
      | none => (((R.layouts K).layout d.1.1).segment s).radial = false ∧
          (((R.layouts K).layout d.1.1).segment s).lo = 0) ∧
    (∀ a : Fin 3, W.velReady K d n s a deg ∧ ∀ i ∈ Finset.range (pdeg + 1), W.velReady K d n s a i) ∧
    ((((R.layouts K).layout d.1.1).segment s).radial = true ∧
        d.2 = CellDatum.sideGradient n s 0 deg ∧ (((R.layouts K).layout d.1.1).segment s).level ≠ 0 ∧
        (∀ u : ℝ, ∑ j ∈ Finset.range ((deg : ℕ) + 1),
            ((j : ℝ) * (((R.layouts K).layout d.1.1).segment s).testCoef deg j) * u ^ (j - 1)
          = ∑ i ∈ Finset.range (pdeg + 1), pcoef i * (((R.layouts K).layout d.1.1).segment s).test i u) ∧
        W.rowVec K d =
          -(((1 / (((R.layouts K).layout d.1.1).segment s).level : ℝ) : ℂ) •
              (W.velRow K d.1 n s 0 deg
                + ((azimuth ((R.layouts K).layout d.1.1).order n : ℂ) * Complex.I) • W.velRow K d.1 n s 1 deg))
          - (((((R.layouts K).layout d.1.1).segment s).test deg (((R.layouts K).layout d.1.1).segment s).hi : ℝ) : ℂ) •
              W.rowVec K ⟨d.1, CellDatum.cornerVelocity n c₁ 2⟩
          + (((((R.layouts K).layout d.1.1).segment s).test deg (((R.layouts K).layout d.1.1).segment s).lo : ℝ) : ℂ) •
              W.cornerRow K d.1 n c₀ 2
          + ∑ i ∈ Finset.range (pdeg + 1), ((pcoef i : ℝ) : ℂ) • W.velRow K d.1 n s 2 i ∨
     (((R.layouts K).layout d.1.1).segment s).radial = false ∧
        d.2 = CellDatum.sideGradient n s 2 deg ∧
        (∀ u : ℝ, u * ∑ j ∈ Finset.range ((deg : ℕ) + 1),
            ((j : ℝ) * (((R.layouts K).layout d.1.1).segment s).testCoef deg j) * u ^ (j - 1)
          = ∑ i ∈ Finset.range (pdeg + 1), pcoef i * (((R.layouts K).layout d.1.1).segment s).test i u) ∧
        W.rowVec K d =
          -((((((R.layouts K).layout d.1.1).segment s).hi * (((R.layouts K).layout d.1.1).segment s).test deg
                (((R.layouts K).layout d.1.1).segment s).hi : ℝ) : ℂ) •
              W.rowVec K ⟨d.1, CellDatum.cornerVelocity n c₁ 0⟩)
          + (((((R.layouts K).layout d.1.1).segment s).lo * (((R.layouts K).layout d.1.1).segment s).test deg
                (((R.layouts K).layout d.1.1).segment s).lo : ℝ) : ℂ) •
              W.cornerRow K d.1 n c₀ 0
          + ∑ i ∈ Finset.range (pdeg + 1), ((pcoef i : ℝ) : ℂ) • W.velRow K d.1 n s 0 i
          - ((azimuth ((R.layouts K).layout d.1.1).order n : ℂ) * Complex.I) • W.velRow K d.1 n s 1 deg)

def Accounted (K : Fin D.mesh.count) (d : CellVar D.mesh K (R.layouts K)) : Prop :=
  match W.reason K d with
  | .key rd re im => W.KeyRow K d rd re im
  | .split w => W.SplitRow K d w
  | .flux w => W.FluxRow K d w
  | .derived rows mult => W.DerivedRow K d rows mult
  | .normal pcoef pdeg => W.NormalRow K d pcoef pdeg
  | .leaf conj source re im => W.LeafRow K d conj source re im
  | .unused => W.UnusedRow K d

end RowEntry

structure TreeRowConditions (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (e : ℝ) (T : TreeEntry D R)
    (W : RowEntry D R T) : Prop where
  embed_eq : ∀ K, T.embed K = W.rowEmbed K
  key_order : T.keyLayout.order = D.azimuthOrder
  head_credit : ∀ j e (ι : ℤ × ℤ), headUnit D R (R.creditOwner j e) ι (Sum.inl (Sum.inl (R.creditCoord j e))) = 0
  justified : ∀ K d, W.Accounted K d
  global_eq : ∀ y : T.Slaved ⊕ T.Free → ℝ,
    (haveI := T.slavedFintype; haveI := T.freeFintype; y ⬝ᵥ (T.globalLeaf *ᵥ y))
      ≤ globalForm D e (fun i => y (Sum.inl (W.kappa i))) (fun i => y (Sum.inr (W.zeta i)))
  freeMap_zero : T.freeMap = 0
  kappa_eval : ∀ i, T.evalCell (W.kappa i) = none ∧ T.evalKappa (W.kappa i) = some i
  head_kernel : ∀ K (ι : D.mesh.resolved K), R.cellForm K *ᵥ headUnit D R K ι.1 = 0 ∧
    (R.cellForm K)ᴴ *ᵥ headUnit D R K ι.1 = 0
  base_zero : ∀ q ∈ D.cert.params, (T.basePoint q).v = 0 ∧ (T.basePoint q).G = 0 ∧ (T.basePoint q).H = 0 ∧
    (T.basePoint q).g = 0 ∧ (T.basePoint q).κ = 0 ∧ (T.basePoint q).F = 0

open Classical in
def InRowRange {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R} (W : RowEntry D R T)
    (K : Fin D.mesh.count) (x : CellVars D R K → ℂ) : Prop :=
  ∃ (y : T.Slaved → ℝ) (β : Fin T.gauge.count → ℂ) (γ : ℤ × ℤ → ℂ),
    (∀ d, ¬ (W.reason K d).IsUnused → x (Sum.inl (Sum.inl d)) = W.rowValue K d y
      + ∑ c, β c * T.gaugeDir K c (Sum.inl (Sum.inl d))
      + ∑ ι ∈ D.mesh.resolved K, γ ι * headUnit D R K ι (Sum.inl (Sum.inl d))) ∧
    (∀ i, (x (Sum.inr (Sum.inl i))).im = 0) ∧ (∀ i, (x (Sum.inr (Sum.inr i))).im = 0)

end Tree

section Initial

end Initial

section CellLayerBreakdown

variable {k : ℕ} {C : Type} {nE nM : ℕ}

end CellLayerBreakdown

end Assembly

end CertCell

end Breakdown

end
end

section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

open CellCert.CellAnalysis CellCert.CellFormula CellCalculus

structure FarFieldValueSets where
  chart : CellCert.GivenFields.ChartParams
  strain : ScalarShape.ChartBound
  meanGrad : ScalarShape.ChartBound
  waveGrad : ScalarShape.ChartBound

structure FarFieldConditions {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (Tb : FarFieldValueSets) : Prop where
  chart_valid : CellCert.GivenFields.IsChartParams Tb.chart
  strain_enclosed : ∀ p ∈ D.mesh.exterior ∩ halfPlane, ∀ σ θ : ℝ, ∀ u : Space,
    inner ℝ (strainOf D.given σ (cylPoint p.1 θ p.2) u) u ≤ Tb.strain.eval Tb.chart (cylPoint p.1 θ p.2) * ‖u‖ ^ 2
  mean_enclosed : ∀ p ∈ D.mesh.exterior ∩ halfPlane,
    opBound (fun a b => labelGrad D.azimuthOrder (0, 0) (vorticityGradOf D.givenHess) p (a, b))
      (Tb.meanGrad.eval Tb.chart (planePoint p))
  wave_enclosed : ∀ p ∈ D.mesh.exterior ∩ halfPlane, ∀ σ θ : ℝ, ∀ u : Space,
    ‖vorticityGradOf D.givenHess σ (cylPoint p.1 θ p.2) u
      - CellMatField.frameMap θ (fun a b => (labelGrad D.azimuthOrder (0, 0) (vorticityGradOf D.givenHess) p (a, b)).re) u‖
      ≤ Tb.waveGrad.eval Tb.chart (cylPoint p.1 θ p.2) * ‖u‖
  charges_eq : ∀ ι, ∀ p ∈ D.mesh.exterior ∩ halfPlane,
    (D.charges none).curl ι p = Tb.strain.eval Tb.chart (planePoint p) ∧
    (D.charges none).product ι p = Tb.meanGrad.eval Tb.chart (planePoint p) ∧
    (D.charges none).gradient ι p = Tb.waveGrad.eval Tb.chart (planePoint p)
  length_common : ∀ ι ι', ∀ p ∈ D.mesh.exterior ∩ halfPlane, (D.charges none).length ι p = (D.charges none).length ι' p
  length_pos : ∀ ι, ∀ p ∈ D.mesh.exterior ∩ halfPlane, 0 < (D.charges none).length ι p
  valueSets_nonneg : ∀ p ∈ D.mesh.exterior ∩ halfPlane,
    0 ≤ Tb.meanGrad.eval Tb.chart (planePoint p) ∧ 0 ≤ Tb.waveGrad.eval Tb.chart (planePoint p)

end Assembly

end CertCell

end Breakdown

end
end

section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CertCell

section Closure

variable {k : ℕ} {C : Type} {nE nM : ℕ}

def PotentialEntryConditions (D : CellLayerData k C nE nM) (R : CellCalculus.CellCalculusEntry D)
    (A : Assembly.AssemblyEntry D R) (P : Assembly.CouplingEntries D R)
    (S : ∀ K : Fin D.mesh.count, (Assembly.CellVars D R K → ℂ) → Prop) : Prop :=
  IsCellMesh D.mesh → CellCalculus.CellCalculusConditions D R →
    Bridge.IsHarmonicExpansion D.givenLabels D.given D.givenHess →
    (∃ B : ℝ, CoerciveWeak.IsWeakSecondDerivState D.given D.givenHess B) → 1 ≤ D.azimuthOrder →
    Assembly.EntryChargesRegular D R → Assembly.AssemblyRegular D R →
    (∀ σ y u w, D.givenHess σ y u w = D.givenHess σ y w u) → Assembly.PotentialConditions D R A P S

structure CellLayerEntries (D : CellLayerData k C nE nM) (R : CellCalculus.CellCalculusEntry D)
    (T : TreeEntry D R) where
  assembly : Assembly.AssemblyEntry D R
  coupling : Assembly.CouplingEntries D R
  offModes : Assembly.OffModeCover D
  exterior : Assembly.ExteriorCover C nE nM
  farField : Assembly.FarFieldValueSets
  rows : Assembly.RowEntry D R T

structure CellLayerEntryConditions (D : CellLayerData k C nE nM) (R : CellCalculus.CellCalculusEntry D)
    (T : TreeEntry D R) (e : ℝ) (Y : CellLayerEntries D R T) : Prop where
  charges_regular : Assembly.EntryChargesRegular D R
  leaves : ∀ K ι i j, AEStronglyMeasurable (fun p => (R.leaves K).localMatrix ι p i j)
      (volume.restrict (D.mesh.box K).rect) ∧ ∃ c : ℝ, ∀ p ∈ (D.mesh.box K).rect, ‖(R.leaves K).localMatrix ι p i j‖ ≤ c
  potential : PotentialEntryConditions D R Y.assembly Y.coupling (Assembly.InRowRange Y.rows)
  pairing : Assembly.PairingConditions D R Y.assembly Y.coupling.pairing (Assembly.InRowRange Y.rows)
  rows : Assembly.RowConditions D R Y.assembly
  row_functionals : Assembly.RowFunctionalConditions D R Y.assembly Y.coupling (Assembly.InRowRange Y.rows)
  tails : Assembly.TailConditions D R Y.assembly
  top_block : ∀ K (ι : D.mesh.resolved K) (x : Assembly.CellVars D R K → ℂ), Assembly.InRowRange Y.rows K x →
    CellCert.CellFormula.quadFormValue ((Y.assembly.blocks K).topBlock ι.1) x = Assembly.topValue D R K ι x
  elimination : Assembly.EliminationConditions D R Y.assembly (Assembly.InRowRange Y.rows)
  rows_gauge_blind : ∀ K (c : Fin T.gauge.count), (Y.assembly.blocks K).rowMap *ᵥ T.gaugeDir K c = 0
  rows_head_blind : ∀ K (ι : D.mesh.resolved K), (Y.assembly.blocks K).rowMap *ᵥ Assembly.headUnit D R K ι.1 = 0
  pressure_blind : ∀ K (d : CellCalculus.CellVar D.mesh K (R.layouts K)),
    Assembly.isPressureDatum ((R.layouts K).layout d.1.1) d.2 = true →
    (∀ j, (Y.assembly.blocks K).potentialKept (Sum.inl (Sum.inl d)) j = 0 ∧
      (Y.assembly.blocks K).potentialKept j (Sum.inl (Sum.inl d)) = 0 ∧
      (Y.assembly.blocks K).pairingKept (Sum.inl (Sum.inl d)) j = 0 ∧
      (Y.assembly.blocks K).pairingKept j (Sum.inl (Sum.inl d)) = 0 ∧
      (Y.assembly.blocks K).top (Sum.inl (Sum.inl d)) j = 0 ∧ (Y.assembly.blocks K).top j (Sum.inl (Sum.inl d)) = 0 ∧
      (Y.coupling.potential K).portForm (Sum.inl (Sum.inl d)) j = 0 ∧
      (Y.coupling.potential K).portForm j (Sum.inl (Sum.inl d)) = 0) ∧
    (∀ ι, (Y.assembly.blocks K).topBlock ι (Sum.inl (Sum.inl d)) = 0 ∧
      ∀ j, (Y.assembly.blocks K).topBlock ι j (Sum.inl (Sum.inl d)) = 0) ∧
    (∀ ι p j, (Y.assembly.blocks K).potentialSource ι (Sum.inl (Sum.inl d)) p j = 0 ∧
      (Y.assembly.blocks K).pairingSource ι (Sum.inl (Sum.inl d)) p j = 0 ∧
      (Y.assembly.blocks K).bandMap ι (Sum.inl (Sum.inl d)) p j = 0)
  off_mode_cover : Assembly.IsOffModeCover D R Y.offModes
  exterior_cover : Assembly.IsExteriorCover D Y.exterior
  exterior_stretch_const : Real.sqrt (7 / 2) ≤ Y.exterior.charges.stretchConst
  far_field_given : Assembly.FarFieldConditions D Y.farField
  tree_rows : Assembly.TreeRowConditions D R e T Y.rows
  gauge_keys : T.GaugeKeyConditions
  real_keys : T.RealKeyConditions
  gauge_transport : T.GaugeRowTransport Y.rows.rowVec

end Closure

end CertCell

end Breakdown

end
end

section

open scoped ContDiff ENNReal

open MeasureTheory

noncomputable section

namespace Breakdown

namespace PotentialShape

open CertCell CertCell.GivenShape AdjointDefect

open CellCert.GivenFields (weightPoly heightRatio radialVec polarVecQ cellCount)

inductive PotComponent where
  | plus
  | minus
  | axial
  deriving DecidableEq

def PotComponent.shift : PotComponent → ℤ
  | .plus => 1
  | .minus => -1
  | .axial => 0

def PotComponent.carriesSine : PotComponent → Bool
  | .axial => false
  | _ => true

structure PotScalar where
  amp : JetSpline
  lowOrder : ℕ
  highOrder : ℕ
  axisPower : ℕ

def polarSine (y : Space) : ℝ := Real.sqrt (1 - heightRatio y ^ 2)

def scalarValue (P : ShapeParams) (κ : FieldKey) (M : ℤ) (withSine : Bool) (S : PotScalar) (σ : ℝ)
    (y : Space) : ℂ :=
  Complex.exp (((2 * Real.pi * (labelTime κ.label : ℝ) * σ + (M : ℝ) * pointAngle y +
      (κ.phaseIndex : ℝ) * P.radialPhase (‖y‖ ^ 2) : ℝ) : ℂ) * Complex.I) *
    weightPoly S.lowOrder S.highOrder (chartCoord P y) *
    (((1 - heightRatio y ^ 2) ^ S.axisPower * (if withSine then polarSine y else 1) : ℝ) : ℂ) *
    S.amp.toSpline.evalHalf (chartCoord P y) (heightRatio y)

def componentValue (P : ShapeParams) (κ : FieldKey) (S : PotComponent → PotScalar) (c : PotComponent)
    (σ : ℝ) (y : Space) : ℂ :=
  scalarValue P κ (labelAzimuth P.azimuthOrder κ.label + c.shift) c.carriesSine (S c) σ y

def coordsOfComponents (gp gn gz : ℂ) : Fin 3 → ℂ :=
  ![(gp + gn) / 2, (gp - gn) / (2 * Complex.I), gz]

structure PotKeyData where
  theta : PotComponent → PotScalar
  phi : PotComponent → PotScalar
  radialFlux : PotComponent → PotScalar
  polarFlux : PotComponent → PotScalar
  pressure : PotScalar

structure PotentialSeries where
  keys : Finset FieldKey
  data : FieldKey → PotKeyData

def vectorPotential (P : ShapeParams) (F : PotentialSeries) (pick : PotKeyData → PotComponent → PotScalar)
    (σ : ℝ) (y : Space) : Space :=
  realPartVec (∑ κ ∈ F.keys, coordsOfComponents (componentValue P κ (pick (F.data κ)) .plus σ y)
    (componentValue P κ (pick (F.data κ)) .minus σ y) (componentValue P κ (pick (F.data κ)) .axial σ y))

def fluxVector (P : ShapeParams) (κ : FieldKey) (K : PotKeyData) (c : PotComponent) (σ : ℝ) (y : Space) :
    Fin 3 → ℂ :=
  fun i => componentValue P κ K.radialFlux c σ y * (radialVec y i : ℂ) +
    componentValue P κ K.polarFlux c σ y * (polarVecQ y i : ℂ)

def fluxEntry (P : ShapeParams) (F : PotentialSeries) (σ : ℝ) (y : Space) (a i : Fin 3) : ℝ :=
  (∑ κ ∈ F.keys, coordsOfComponents (fluxVector P κ (F.data κ) .plus σ y i)
    (fluxVector P κ (F.data κ) .minus σ y i) (fluxVector P κ (F.data κ) .axial σ y i) a).re

def fluxMap (P : ShapeParams) (F : PotentialSeries) (σ : ℝ) (y : Space) : Space →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.of fun a i => fluxEntry P F σ y a i))

def pressureValue (P : ShapeParams) (F : PotentialSeries) (σ : ℝ) (y : Space) : ℝ :=
  (∑ κ ∈ F.keys, scalarValue P κ (labelAzimuth P.azimuthOrder κ.label) false (F.data κ).pressure σ y).re

def PotentialSeries.toPotentialData (P : ShapeParams) (F : PotentialSeries) : PotentialData :=
  ⟨vectorPotential P F PotKeyData.theta, vectorPotential P F PotKeyData.phi, fluxMap P F, pressureValue P F⟩

structure IsJetMesh (A : JetAxis) (lo hi : ℝ) : Prop where
  sorted : A.breaks.Pairwise (· < ·)
  first : A.breaks.head? = some lo
  last : A.breaks.getLast? = some hi

def StartVanishOrder (H : JetSpline) (z : ℕ) : Prop :=
  ∀ p < z, ∀ e, H.coef (JetDof.node 0 p) e = 0

def EndVanishOrder (H : JetSpline) (z : ℕ) : Prop :=
  ∀ p < z, ∀ e, H.coef (JetDof.node (cellCount H.tAxis.breaks) p) e = 0

def dofMeetsEndCells (N : ℕ) : JetDof → Prop
  | .node k _ => k ≤ 1 ∨ N - 1 ≤ k
  | .bubble i _ => i = 0 ∨ N - 1 ≤ i

def AxisCellsVanish (H : JetSpline) : Prop :=
  ∀ d, ∀ e ∈ H.xAxis.dofs, dofMeetsEndCells (cellCount H.xAxis.breaks) e → H.coef d e = 0

def StartRowConstant (H : JetSpline) : Prop :=
  (∀ e ∈ H.xAxis.dofs, (∀ k, e ≠ JetDof.node k 0) → H.coef (JetDof.node 0 0) e = 0) ∧
    ∀ k k', k ≤ cellCount H.xAxis.breaks → k' ≤ cellCount H.xAxis.breaks →
      H.coef (JetDof.node 0 0) (JetDof.node k 0) = H.coef (JetDof.node 0 0) (JetDof.node k' 0)

structure IsPotentialScalar (lowBound highBound : ℕ) (S : PotScalar) : Prop where
  smooth_class : IsJetClass 1 1 S.amp
  start_order : ∃ z ≤ S.amp.tAxis.depth, lowBound ≤ S.lowOrder + z ∧ StartVanishOrder S.amp z
  end_order : ∃ z ≤ S.amp.tAxis.depth, highBound ≤ S.highOrder + z ∧ EndVanishOrder S.amp z

structure IsPotentialSeries (F : PotentialSeries) : Prop where
  theta_scalar : ∀ κ ∈ F.keys, ∀ c, IsPotentialScalar 2 2 ((F.data κ).theta c)
  phi_scalar : ∀ κ ∈ F.keys, ∀ c, IsPotentialScalar 2 1 ((F.data κ).phi c)
  theta_axis : ∀ κ ∈ F.keys, κ.label.1 ≠ 0 → ∀ c,
    1 ≤ ((F.data κ).theta c).axisPower ∨ AxisCellsVanish ((F.data κ).theta c).amp
  phi_axis : ∀ κ ∈ F.keys, κ.label.1 ≠ 0 → ∀ c,
    1 ≤ ((F.data κ).phi c).axisPower ∨ AxisCellsVanish ((F.data κ).phi c).amp
  radialFlux_mesh : ∀ κ ∈ F.keys, ∀ c, IsJetAxis ((F.data κ).radialFlux c).amp.tAxis 0 1 ∧
    IsJetMesh ((F.data κ).radialFlux c).amp.xAxis (-1) 1
  polarFlux_mesh : ∀ κ ∈ F.keys, ∀ c, IsJetMesh ((F.data κ).polarFlux c).amp.tAxis 0 1 ∧
    IsJetAxis ((F.data κ).polarFlux c).amp.xAxis (-1) 1
  flux_end : ∀ κ ∈ F.keys, ∀ c,
    (∃ z ≤ ((F.data κ).radialFlux c).amp.tAxis.depth, 2 ≤ ((F.data κ).radialFlux c).highOrder + z ∧
      EndVanishOrder ((F.data κ).radialFlux c).amp z) ∧
    (∃ z ≤ ((F.data κ).polarFlux c).amp.tAxis.depth, 2 ≤ ((F.data κ).polarFlux c).highOrder + z ∧
      EndVanishOrder ((F.data κ).polarFlux c).amp z)
  pressure_class : ∀ κ ∈ F.keys, IsJetClass 0 0 (F.data κ).pressure.amp
  pressure_end : ∀ κ ∈ F.keys, ∃ z ≤ (F.data κ).pressure.amp.tAxis.depth,
    2 ≤ (F.data κ).pressure.highOrder + z ∧ EndVanishOrder (F.data κ).pressure.amp z
  pressure_axis : ∀ κ ∈ F.keys, κ.label.1 ≠ 0 →
    1 ≤ (F.data κ).pressure.axisPower ∧ (1 ≤ (F.data κ).pressure.lowOrder ∨ StartVanishOrder (F.data κ).pressure.amp 1)
  pressure_start : ∀ κ ∈ F.keys, κ.label.1 = 0 →
    1 ≤ (F.data κ).pressure.lowOrder ∨ StartRowConstant (F.data κ).pressure.amp

structure CylModeData where
  labels : Finset (ℤ × ℤ)
  amp : ℤ × ℤ → Fin 3 → JetSpline

def cylField (m : ℕ) (G : CylModeData) (σ : ℝ) (y : Space) : Space :=
  ∑ ι ∈ G.labels, ∑ a : Fin 3,
    (labelPhase m ι σ (pointAngle y) * (((pointPlane y).1 : ℝ) : ℂ) *
      ((G.amp ι a).toSpline.evalHalf (pointPlane y).1 (pointPlane y).2)).re • frameUnit (pointAngle y) a

def VanishesBeyond (H : JetSpline) (R : ℝ) : Prop :=
  (∀ k p e, R ≤ |H.tAxis.breaks.getD k R| → H.coef (JetDof.node k p) e = 0) ∧
  (∀ i s e, R ≤ |H.tAxis.breaks.getD i R| → R ≤ |H.tAxis.breaks.getD (i + 1) R| →
    H.coef (JetDof.bubble i s) e = 0) ∧
  (∀ d k p, R ≤ |H.xAxis.breaks.getD k R| → H.coef d (JetDof.node k p) = 0) ∧
  (∀ d i s, R ≤ |H.xAxis.breaks.getD i R| → R ≤ |H.xAxis.breaks.getD (i + 1) R| →
    H.coef d (JetDof.bubble i s) = 0)

structure IsCylModeData (Rmesh Rsupp : ℝ) (G : CylModeData) : Prop where
  support_lt : 0 < Rsupp ∧ Rsupp < Rmesh
  axes : ∀ ι ∈ G.labels, ∀ a, IsJetAxis (G.amp ι a).tAxis 0 Rmesh ∧ IsJetAxis (G.amp ι a).xAxis (-Rmesh) Rmesh
  support_break : ∀ ι ∈ G.labels, ∀ a, Rsupp ∈ (G.amp ι a).tAxis.breaks ∧ Rsupp ∈ (G.amp ι a).xAxis.breaks ∧
    -Rsupp ∈ (G.amp ι a).xAxis.breaks
  vanish : ∀ ι ∈ G.labels, ∀ a, VanishesBeyond (G.amp ι a) Rsupp

structure PinShapeEntry (k : ℕ) where
  mesh : CellMesh
  azimuthOrder : ℕ
  pinCells : Fin k → CellMatField mesh.count
  cells : Fin k → CylModeData
  cellMesh : ℝ
  cellSupport : ℝ
  params : Fin k → ShapeParams
  generators : Fin k → TimeFieldData
  edge : Fin k → ℝ

def PinShapeEntry.pinData {k : ℕ} (R : PinShapeEntry k) : PinData k :=
  ⟨fun l => cylField R.azimuthOrder (R.cells l), fun l => shapeInfoField (R.params l) (R.generators l)⟩

def PinShapeEntry.pinField {k : ℕ} (R : PinShapeEntry k) (l : Fin k) : ℝ → Space → (Space →L[ℝ] Space) :=
  (R.pinCells l).field R.mesh.box R.azimuthOrder

structure IsPinShapeEntry {k : ℕ} (R : PinShapeEntry k) : Prop where
  mesh_valid : IsCellMesh R.mesh
  cells_valid : ∀ l, IsCylModeData R.cellMesh R.cellSupport (R.cells l)
  params_valid : ∀ l, IsShapeParams (R.params l)
  generators_valid : ∀ l, IsCompactTimeFieldData (R.edge l) (R.generators l)
  generators_break : ∀ l, HasEdgeBreak (R.edge l) (R.generators l)

end PotentialShape

end Breakdown

end
end

section

open scoped ContDiff ENNReal

open MeasureTheory Breakdown.CertCell Breakdown.CertCell.GivenShape

noncomputable section

namespace Breakdown

namespace CellLayerSystem

structure CertificateClauses {k : ℕ} (d : ExtendedCertificateData k) : Prop where
  radius_nonneg : ∀ j ∈ d.adjointSet, 0 ≤ d.radius j
  stiffRadius_nonneg : 0 ≤ d.stiffRadius
  scale_ne_zero : ∀ j, d.scale j ≠ 0
  weight_le_weightMax : d.weight ≤ d.weightMax
  multiplierWeight_pos : 0 < d.multiplierWeight
  coerciveL2_nonneg : 0 ≤ d.coerciveL2
  coercivePin_nonneg : 0 ≤ d.coercivePin
  rowBound_nonneg : 0 ≤ d.rowBound
  gapSize_nonneg : 0 ≤ d.gapSize
  formShift_nonneg : 0 ≤ d.formShift
  transfer_lt : d.transferLoss < 1
  coerciveTotal_ge : d.coerciveL2 + d.rowBound ≤ (1 - d.transferLoss) * d.coerciveTotal
  coerciveTotal_pos : 0 < d.coerciveTotal
  actuatorBound_nonneg : 0 ≤ d.actuatorBound
  modelFormBound_nonneg : 0 ≤ d.modelFormBound
  formBound_ge : d.modelFormBound + d.formShift ≤ d.formBound
  sizeBound_nonneg : 0 ≤ d.sizeBound
  supBound_pos : 0 < d.supBound
  period_le : ∀ q ∈ d.params, d.period q ≤ d.periodMax
  twist_pos : 0 < d.twist
  twist_mem : d.twist = 1 ∨ (d.twist = 2 ∧ ∃ Q, (Q, (1 / 2 : ℝ)) ∈ d.symmetries)
  actuator_norm : ∑ i, periodLIntegral (fun σ y => ‖d.actuator i σ y‖ ^ 2) ≤
    ENNReal.ofReal (d.actuatorBound ^ 2)
  defect_nonneg : ∀ q ∈ d.params, 0 ≤ d.defectBound q ∧ 0 ≤ d.defectRowBound q
  defect_l2 : ∀ q ∈ d.params,
    periodLIntegral (fun σ y => ‖d.defect q σ y‖ ^ 2) ≤ ENNReal.ofReal (d.defectBound q ^ 2)
  defect_rows : ∀ q ∈ d.params, d.rows (d.defect q) ≤ d.defectRowBound q
  defect_le : ∀ q ∈ d.params, d.defectBound q ≤ d.defectMax
  size : ∀ q ∈ d.params, d.coerciveL2 * d.defectBound q + d.defectRowBound q
    + d.coercivePin * vecNorm (d.targetGap q) ≤ (1 - d.transferLoss) * d.sizeBound
  small_first : 2 * d.coerciveTotal * supBoundFactor d.weight * d.supBound < 1
  small_second : 4 * d.sizeBound ^ 2 * ((1 / d.weight + 2 * (d.periodMax / d.twist) * d.formBound)
      + 2 * (d.periodMax / d.twist) * (d.actuatorBound / d.multiplierWeight)
      + 2 * (d.periodMax / d.twist) / d.coerciveTotal) ≤ d.supBound ^ 2
  small_third : 4 * (1 / d.weight + 2 * (d.periodMax / d.twist) * d.formBound) * d.sizeBound ^ 2
    + 4 * (d.periodMax / d.twist) * d.sizeBound * (d.defectMax
      + 2 * supBoundFactor d.weight * d.sizeBound * d.supBound
      + 2 * (d.actuatorBound / d.multiplierWeight) * d.sizeBound) ≤ d.supBound ^ 2
  frame_unit : IsUnit d.frame
  adjoint_l2 : ∀ j ∈ d.adjointSet, ∀ q ∈ d.params, ∀ σ,
    ∫⁻ y, ENNReal.ofReal (‖d.adjoint j q σ y‖ ^ 2) ≤ ENNReal.ofReal (d.adjointL2 j ^ 2)
  adjointL2_nonneg : ∀ j ∈ d.adjointSet, 0 ≤ d.adjointL2 j
  adjointDefect_nonneg : ∀ j ∈ d.adjointSet, 0 ≤ d.adjointDefect j
  adjointQuad_nonneg : ∀ j ∈ d.adjointSet, 0 ≤ d.adjointQuad j
  adjoint_inclusion : ∀ j ∈ d.adjointSet, ∀ q ∈ d.params,
    d.adjointQuad j * (2 * d.sizeBound) ^ 2 + 2 * d.sizeBound * Real.sqrt (d.adjointDefect j ^ 2
      + (vecNorm (d.actuatorAdjointError q j) / d.multiplierWeight) ^ 2) + d.adjointOffset j ≤
      |d.scale j| * d.radius j
  stiffNorm_nonneg : 0 ≤ d.stiffNorm
  stiff_norm : ∀ x : Fin k → ℝ, ∑ j ∈ d.adjointSetᶜ, (∑ i, d.frame i j * x i) ^ 2 ≤
    d.stiffNorm ^ 2 * ∑ i, x i ^ 2
  stiff_offset : ∀ q ∈ d.params, Real.sqrt (∑ j ∈ d.adjointSetᶜ,
    (∑ i, d.frame i j * d.multiplier q i - d.scale j * q j) ^ 2) ≤ d.stiffOffset
  stiff_inclusion : 2 * d.sizeBound * d.stiffNorm / d.multiplierWeight + d.stiffOffset ≤ d.stiffRadius
  nontrivial : ∀ q ∈ d.params, 4 * d.sizeBound ^ 2 / d.weight <
    (periodLIntegral (fun σ y => matSq (fderiv ℝ (d.profile q σ) y))).toReal

structure CoerciveNumbers where
  epsSup : ℝ
  epsGradSup : ℝ
  ratio : ℝ
  globalError : ℝ

structure ShiftNumbers where
  centreSup : ℝ
  centreGrad : ℝ
  boxSup : ℝ
  boxGrad : ℝ

structure ShiftNumbersBounded {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (P : CellReduction.Instantiation.ProfileShapeEntry k) (N : ShiftNumbers) : Prop where
  centreSup_nonneg : 0 ≤ N.centreSup
  centreGrad_nonneg : 0 ≤ N.centreGrad
  boxSup_nonneg : 0 ≤ N.boxSup
  boxGrad_nonneg : 0 ≤ N.boxGrad
  centre_sup : ∀ σ y, ‖P.field 0 σ y - D.given σ y‖ ≤ N.centreSup
  box_sup : ∀ q ∈ D.cert.params, ∀ σ y, ‖P.field q σ y - P.field 0 σ y‖ ≤ N.boxSup
  centre_grad : ∀ σ, (∫⁻ y, ENNReal.ofReal (‖fderiv ℝ (fun x => P.field 0 σ x - D.given σ x) y‖ ^ 2)) ≤
    ENNReal.ofReal (N.centreGrad ^ 2)
  box_grad : ∀ q ∈ D.cert.params, ∀ σ,
    (∫⁻ y, ENNReal.ofReal (‖fderiv ℝ (fun x => P.field q σ x - P.field 0 σ x) y‖ ^ 3)) ≤
      ENNReal.ofReal (N.boxGrad ^ 3)
  gap_sum : CertReduction.gapGradCoeff D.cert.weight false * N.centreGrad + N.centreSup / Real.sqrt D.cert.weight
    + (CertReduction.gapGradCoeff D.cert.weight true * N.boxGrad + N.boxSup / Real.sqrt D.cert.weight) ≤
      D.cert.gapSize
  shift_sum : CertReduction.shiftGradCoeff D.cert.weight false * N.centreGrad
    + N.centreSup / (2 * Real.sqrt D.cert.weight)
    + (CertReduction.shiftGradCoeff D.cert.weight true * N.boxGrad + N.boxSup / (2 * Real.sqrt D.cert.weight)) ≤
      D.cert.formShift

structure PotentialEntries (k : ℕ) where
  series : Fin k → PotentialShape.PotentialSeries
  params : Fin k → ShapeParams
  pins : PotentialShape.PinShapeEntry k

structure PotentialEntriesBounded {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (P : PotentialEntries k) (r : Fin k → AdjointDefect.AdjointDefectEntry k) : Prop where
  params_valid : ∀ j ∈ D.cert.adjointSet, IsShapeParams (P.params j)
  series_valid : ∀ j ∈ D.cert.adjointSet, PotentialShape.IsPotentialSeries (P.series j)
  pins_valid : PotentialShape.IsPinShapeEntry P.pins
  centre_eq : ∀ j ∈ D.cert.adjointSet, (r j).centrePotential = (P.series j).toPotentialData (P.params j)
  pins_eq : ∀ j ∈ D.cert.adjointSet, (r j).pins = P.pins.pinData
  pinField_eq : P.pins.pinField = D.pinField

structure ReductionEntries (k : ℕ) where
  profile : CellReduction.Instantiation.ProfileShapeEntry k
  pressure : CellReduction.Instantiation.PressureShapeEntry k
  adjointFields : CellReduction.Instantiation.AdjointShapeEntry k
  offset : CellReduction.Instantiation.OffsetExpansionEntry k
  shift : ShiftNumbers
  modelForm : CertReduction.ModelFormNumbers
  adjointQuad : CertReduction.AdjointQuadNumbers k
  adjointDefect : Fin k → AdjointDefect.AdjointDefectEntry k
  potentials : PotentialEntries k

structure CellSystemCondition {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (X : Instance.InstanceData k C nE nM) (R : CellCalculus.CellCalculusEntry D) (T : TreeEntry D R)
    (Y : CellLayerEntries D R T) (N : CoerciveNumbers) (B : ReductionEntries k) : Prop where
  cell : CellHypothesis D X R T N.globalError
  shape_valueSets : GivenShape.ShapeValuesFacts D
  entry_conditions : CellLayerEntryConditions D R T N.globalError Y
  enclosure_numbers : ∀ q ∈ D.cert.params, InstanceSplit.EnclosureAdmissibleClauses (D.pieces q) (D.cert.period q)
    (D.bounds q) D.given D.givenHess N.epsSup N.epsGradSup N.ratio
  coerciveL2_ge : Real.sqrt ((1 + N.epsSup + N.epsGradSup / Real.sqrt D.cert.weight) ^ 2 / D.coercivity
    + N.ratio / (D.pieces 0).cμ) / Real.sqrt D.coercivity ≤ D.cert.coerciveL2
  coercivePin_ge : Real.sqrt (D.pinWeight / D.coercivity) ≤ D.cert.coercivePin
  certificate : CertificateClauses D.cert
  instantiation : CellReduction.Instantiation.InstantiationBounded D B.profile B.pressure B.adjointFields
  offset_expansion : CellReduction.Instantiation.IsOffsetExpansionEntry D B.profile B.pressure B.adjointFields B.offset
  shift_numbers : ShiftNumbersBounded D B.profile B.shift
  frozen_form : CertReduction.FrozenFormBounded D.cert B.modelForm
  adjoint_quadratic : CertReduction.AdjointQuadraticBounded D.cert B.adjointQuad
  adjoint_links : CellReduction.Instantiation.AdjointEntryLinks D B.profile B.adjointFields B.offset B.adjointDefect
  potential_entries : PotentialEntriesBounded D B.potentials B.adjointDefect
  adjoint_defect : ∀ j ∈ D.cert.adjointSet, AdjointDefect.AdjointDefectBounded D.cert j (B.adjointDefect j)

end CellLayerSystem

end Breakdown

end
end
end

