import Auxiliary.EnergyLeafComponent

namespace AlpogeBuckmaster.Translation.EnergyLeaf

open Breakdown.CellCert Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula Breakdown.CellCert.CellEnergy Matrix

noncomputable section

def paperComponentTestMoments (K : CellBox) (B : CellBases) (Q : ℕ) {A : Type}
    (pair : A → ℝ × ℝ → ℝ) (weight : ℝ × ℝ → ℝ) (test : A → ℝ × ℝ → ℝ) :
    ComponentTestMoments Q A where
  pair i jl := rectIntegral K (fun p => basisFn B jl.1 jl.2 p * pair i p)
  gram i i' := rectIntegral K (fun p => weight p * test i p * test i' p)

open Classical in
def paperComponentMoments (K : CellBox) (B : CellBases) (Q q : ℕ) : ComponentMoments Q q where
  radialProj jl jl' := K.innerRadius * rectIntegral K (fun p => K.lineWeight p.1 * (1 - K.refR p.1 ^ 2)
    * radialSlope (basisFn B jl.1 jl.2) p * radialSlope (basisFn B jl'.1 jl'.2) p)
  heightProj jl jl' := K.innerRadius * rectIntegral K (fun p => K.lineWeight p.1 * (1 - K.refZ p.2 ^ 2)
    * heightSlope (basisFn B jl.1 jl.2) p * heightSlope (basisFn B jl'.1 jl'.2) p)
  radialInner := paperComponentTestMoments K B Q
    (fun jl p => -radialSlope (fun p' => radialInnerWeight K p' * monomial jl.1 jl.2 p') p)
    (radialInnerWeight K) (fun jl => monomial jl.1 jl.2)
  heightInner := paperComponentTestMoments K B Q
    (fun jl p => -heightSlope (fun p' => heightInnerWeight K p' * monomial jl.1 jl.2 p') p)
    (heightInnerWeight K) (fun jl => monomial jl.1 jl.2)
  radialOuter := paperComponentTestMoments K B Q
    (fun jl p => -radialSlope (fun p' => p'.1 * K.refR p'.1 * radialOuterTest K jl.1 jl.2 p') p)
    (fun p => p.1) (fun jl => radialOuterTest K jl.1 jl.2)
  heightOuter := paperComponentTestMoments K B Q
    (fun jl p => -heightSlope (fun p' => p'.1 * K.refZ p'.2 * monomial jl.1 jl.2 p') p)
    (fun p => p.1) (fun jl => monomial jl.1 jl.2)
  angularAxis := paperComponentTestMoments K B Q
    (fun jl => angularTest jl.1 jl.2) (fun p => p.1) (fun jl => angularTest jl.1 jl.2)
  angularOff := paperComponentTestMoments K B Q
    (fun jl p => angularOffWeight K p * angularTest jl.1 jl.2 p)
    (angularOffWeight K) (fun jl => angularTest jl.1 jl.2)
  heightMoment l l' := heightMoment K B l l'
  radialMoment j j' := radialMoment K B j j'
  radialEndpoint e j :=
    let r := if e = 0 then K.r₁ else K.r₂
    r * K.lineWeight r * r ^ (j : ℕ)
  heightEndpoint e l := (if e = 0 then K.z₁ else K.z₂) ^ (l : ℕ)
  radiusInverse := K.r₂⁻¹
  onAxis := decide (K.r₁ = 0)

variable {D : Type} [DecidableEq D] {modes : Finset ℤ} {Q q : ℕ}
  {K : CellBox} {B : CellBases} {M : ComponentMoments Q q} (I : LowIndex D modes Q q)

theorem ComponentMoments.componentForm_eq (h : M = paperComponentMoments K B Q q)
    (m : ℕ) (n : modes) (C : Fin 3 → Fin 3 → ℂ) :
    M.componentForm I n C m = CellEnergy.componentForm K B I m n C := by
  classical
  subst M
  have axis : ((paperComponentMoments K B Q q).onAxis = true) = (K.r₁ = 0) :=
    decide_eq_true_eq
  unfold ComponentMoments.componentForm CellEnergy.componentForm
  simp only [axis]
  rfl

theorem ComponentMoments.energyForm_eq (h : M = paperComponentMoments K B Q q) (m : ℕ)
    (energyWeight vorticityWeight tailShift : ℤ → ℝ) :
    M.energyForm I m energyWeight vorticityWeight tailShift =
      CellEnergy.energyForm K B I m energyWeight vorticityWeight tailShift := by
  simp only [ComponentMoments.energyForm, CellEnergy.energyForm, M.componentForm_eq I h]

end
end AlpogeBuckmaster.Translation.EnergyLeaf
