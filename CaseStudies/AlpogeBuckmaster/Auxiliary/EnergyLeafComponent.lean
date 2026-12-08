import PaperDefinitions

namespace AlpogeBuckmaster.Translation.EnergyLeaf

open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellEnergy Matrix

structure ComponentTestMoments (Q : ℕ) (A : Type) where
  pair : A → (Fin (Q + 1) × Fin (Q + 1)) → ℝ
  gram : Matrix A A ℝ

structure ComponentMoments (Q q : ℕ) where
  radialProj : Matrix (Fin (Q + 1) × Fin (Q + 1)) (Fin (Q + 1) × Fin (Q + 1)) ℝ
  heightProj : Matrix (Fin (Q + 1) × Fin (Q + 1)) (Fin (Q + 1) × Fin (Q + 1)) ℝ
  radialInner : ComponentTestMoments Q (Fin (Q - 1) × Fin (Q + 1))
  heightInner : ComponentTestMoments Q (Fin Q × Fin Q)
  radialOuter : ComponentTestMoments Q (Fin Q × Fin (q + 1))
  heightOuter : ComponentTestMoments Q (Fin (q + 1) × Fin (Q + 1))
  angularAxis : ComponentTestMoments Q (Fin (Q + 1) × Fin (Q + 1))
  angularOff : ComponentTestMoments Q (Fin Q × Fin (Q + 1))
  heightMoment : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ
  radialMoment : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ
  radialEndpoint : Fin 2 → Fin Q → ℝ
  heightEndpoint : Fin 2 → Fin (Q + 1) → ℝ
  radiusInverse : ℝ
  onAxis : Bool

noncomputable section

variable {D : Type} [DecidableEq D] {modes : Finset ℤ} {Q q : ℕ}
  (I : LowIndex D modes Q q) (n : modes) (C : Fin 3 → Fin 3 → ℂ)

def ComponentTestMoments.pairRow {A : Type} (M : ComponentTestMoments Q A)
    (i : A) (d : D) : ℂ :=
  ∑ j : Fin (Q + 1), ∑ l : Fin (Q + 1),
    (M.pair i (j, l) : ℂ) * lowRow I n C j l d

def ComponentMoments.radialOuterRow (M : ComponentMoments Q q)
    (j : Fin Q) (l : Fin (q + 1)) (d : D) : ℂ :=
  (∑ l', (M.heightMoment l l' : ℂ) *
    ((M.radialEndpoint 1 j : ℂ) * radialFaceComp I n C 1 l' d
      + (M.radialEndpoint 0 j : ℂ) * radialFaceComp I n C 0 l' d))
    + M.radialOuter.pairRow I n C (j, l) d

def ComponentMoments.heightOuterRow (M : ComponentMoments Q q)
    (j : Fin (q + 1)) (l : Fin (Q + 1)) (d : D) : ℂ :=
  (∑ j', (M.radialMoment j j' : ℂ) *
    ((M.heightEndpoint 1 l : ℂ) * heightFaceComp I n C 1 j' d
      + (M.heightEndpoint 0 l : ℂ) * heightFaceComp I n C 0 j' d))
    + M.heightOuter.pairRow I n C (j, l) d

def ComponentMoments.componentForm (M : ComponentMoments Q q) (m : ℕ) : Matrix D D ℂ :=
  let rows := fun jl : Fin (Q + 1) × Fin (Q + 1) => lowRow I n C jl.1 jl.2
  let angular := angularArray (azimuth m n) C
  formOfRows rows (M.radialProj.map Complex.ofReal)
    + (if M.onAxis then 0 else
        testSupForm (M.radialInner.pairRow I n C) (M.radialInner.gram.map Complex.ofReal))
    + testSupForm (fun jl => M.radialOuterRow I n C jl.1 jl.2)
        (M.radialOuter.gram.map Complex.ofReal)
    + formOfRows rows (M.heightProj.map Complex.ofReal)
    + (if M.onAxis then 0 else
        testSupForm (M.heightInner.pairRow I n C) (M.heightInner.gram.map Complex.ofReal))
    + testSupForm (fun jl => M.heightOuterRow I n C jl.1 jl.2)
        (M.heightOuter.gram.map Complex.ofReal)
    + (if M.onAxis then
        testSupForm (M.angularAxis.pairRow I n angular) (M.angularAxis.gram.map Complex.ofReal)
      else
        formOfRows (fun jl : Fin (Q + 1) × Fin (Q + 1) => lowRow I n angular jl.1 jl.2)
          (fun jl jl' => if jl = jl' then (M.radiusInverse : ℂ) else 0)
        + testSupForm (M.angularOff.pairRow I n angular) (M.angularOff.gram.map Complex.ofReal))

def ComponentMoments.energyForm (M : ComponentMoments Q q) (m : ℕ)
    (energyWeight vorticityWeight tailShift : ℤ → ℝ) : Matrix D D ℂ :=
  ∑ n : modes,
    ((energyWeight n : ℂ) • ∑ a : Fin 3, ∑ b : Fin 3, M.componentForm I n (unitArray a b) m
      + (vorticityWeight n : ℂ) • ∑ i : Fin 3, M.componentForm I n (curlArray i) m
      - (tailShift n : ℂ) • topForm I n)

end
end AlpogeBuckmaster.Translation.EnergyLeaf
