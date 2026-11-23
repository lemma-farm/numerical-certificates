import Translation.AssemblyPotentialCover

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open Breakdown Breakdown.CertCell Assembly CellCalculus
open AssemblyRows (WeakMargins StrictMargins)
open private memberMargin of_memberMargin from Translation.AssemblyRowFunctionalBudgets

noncomputable section
variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}

/-- A right inverse of the curl-gradient contraction on the supplied array.
The paper requires the curl gradient of this array and allows any lift. -/
def curlGradLift (G : Fin 3 → Fin 3 → ℂ) (a : Fin 3 × Fin 3 × Fin 3) : ℂ :=
  if a.1 = 2 ∧ a.2.2 = 1 then G 0 a.2.1
  else if a.1 = 0 ∧ a.2.2 = 2 then G 1 a.2.1
  else if a.1 = 1 ∧ a.2.2 = 0 then G 2 a.2.1
  else 0

theorem curlGradLift_eval (G : Fin 3 → Fin 3 → ℂ) (i l : Fin 3) :
    curlGradOfSecondDeriv (curlGradLift G) (i, l) = G i l := by
  fin_cases i <;> norm_num [curlGradOfSecondDeriv, Fin.sum_univ_succ, curlGradLift, alternatingSymbol]

/-- Group wave fields are read from the existing polynomial model at the group's shift. -/
def waveEntryOf (D : CellLayerData k C nE nM) (K : Fin D.mesh.count)
    (harmonics : Finset (ℤ × ℤ)) (shift : ℤ) (strain grad balance length : ℝ) : Bridge.CrossWaveEntry where
  azimuthOrder := D.azimuthOrder
  waveModes := harmonics.image Prod.fst
  strainMode n p ab := D.model.strain.planeValue D.mesh.box K (n, shift) ab.1 ab.2 p
  vorticityGradMode n p := curlGradLift (fun a b =>
    D.model.vorticityGrad.planeValue D.mesh.box K (n, shift) a b p)
  region := (D.mesh.box K).rect
  strainBound := strain
  vorticityGradBound := grad
  balance := balance
  length := length

def waveEntry (D : CellLayerData k C nE nM) (K : Fin D.mesh.count) {V : Type} (q : PotentialData V)
    (i : Fin q.groupCount) : Bridge.CrossWaveEntry :=
  waveEntryOf D K (q.groupHarmonics i) (q.groupShift i) (q.groupStrain i) (q.groupGrad i)
    (q.groupBalance i) q.length

def withWaves (D : CellLayerData k C nE nM) {R : CellCalculusEntry D} (P : CouplingEntries D R) : CouplingEntries D R :=
  {P with potential := fun K => {P.potential K with groupWave := waveEntry D K (P.potential K)}}

def waveStrain (X : Bridge.CrossWaveEntry) (p : ℝ × ℝ) (θ : ℝ) (u : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun i => ∑ j : Fin 3,
    (∑ n ∈ X.waveModes, Bridge.azimuthPhase X.azimuthOrder n θ
      * ((X.strainMode n p (i, j) + X.strainMode n p (j, i)) / 2)) * u j

def waveGrad (X : Bridge.CrossWaveEntry) (p : ℝ × ℝ) (θ : ℝ) (u : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun j => ∑ l : Fin 3,
    (∑ n ∈ X.waveModes, Bridge.azimuthPhase X.azimuthOrder n θ
      * curlGradOfSecondDeriv (X.vorticityGradMode n p) (j, l)) * u l

def waveTrace (X : Bridge.CrossWaveEntry) (p : ℝ × ℝ) (θ : ℝ) : ℂ :=
  ∑ j : Fin 3, ∑ n ∈ X.waveModes,
    Bridge.azimuthPhase X.azimuthOrder n θ * curlGradOfSecondDeriv (X.vorticityGradMode n p) (j, j)

/-- The mode list and pointwise matrix tests inspect the canonical wave
computed from the polynomial coefficients of the same decoded cell model. -/
structure WaveChecks (P : CouplingEntries D R) : Prop where
  shift : ∀ K i, StrictMargins (fun β : (P.potential K).groupHarmonics i =>
    memberMargin (β.1.2 = (P.potential K).groupShift i))
  majorant : ∀ K i, let q := P.potential K
    let X := waveEntry D K q i
    ∀ p ∈ (D.mesh.box K).rect, ∀ θ u,
      WeakMargins (![q.groupStrain i ^ 2 * cnormSq u - cnormSq (waveStrain X p θ u),
        q.groupGrad i ^ 2 * cnormSq u - cnormSq (waveGrad X p θ u)] : Fin 2 → ℝ)
  trace : ∀ K i, (P.potential K).groupKappa i = Real.sqrt (7 / 2) →
    ∀ p θ, WeakMargins (fun _ : Fin 1 => -‖waveTrace (waveEntry D K (P.potential K) i) p θ‖ ^ 2)

namespace WaveChecks

variable {A : AssemblyEntry D R} {P : CouplingEntries D R} (h : WaveChecks P)
include h

theorem harmonics (K : Fin D.mesh.count) (i : Fin (P.potential K).groupCount) :
    (P.potential K).groupHarmonics i = (waveEntry D K (P.potential K) i).waveModes.image
      (fun n => (n, (P.potential K).groupShift i)) := by
  ext β
  constructor
  · intro hb
    have eq := of_memberMargin ((h.shift K i).pos ⟨β, hb⟩)
    exact Finset.mem_image.mpr ⟨β.1, Finset.mem_image.mpr ⟨β, hb, rfl⟩, Prod.ext rfl eq.symm⟩
  · intro hb
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨β, hb, eq⟩ := Finset.mem_image.mp hn
    have shift := of_memberMargin ((h.shift K i).pos ⟨β, hb⟩)
    exact (Prod.ext eq shift : β = (n, (P.potential K).groupShift i)) ▸ hb

theorem valid (l : LocalChecks A P) (m : 1 ≤ D.azimuthOrder)
    (K : Fin D.mesh.count) (i : Fin (P.potential K).groupCount) :
    Bridge.IsCrossWaveEntry (waveEntry D K (P.potential K) i) where
  order_pos := m
  strainBound_nonneg := (l.group_pos K i).2.1
  vorticityGradBound_nonneg := (l.group_pos K i).2.2
  balance_pos := (l.group_pos K i).1
  length_pos := l.length_pos K
  strain_majorant := fun p hp θ u => sub_nonneg.mp ((h.majorant K i p hp θ u).nonneg 0)
  vorticityGrad_majorant := fun p hp θ u => sub_nonneg.mp ((h.majorant K i p hp θ u).nonneg 1)

theorem trace_zero (K : Fin D.mesh.count) (i : Fin (P.potential K).groupCount)
    (hk : (P.potential K).groupKappa i = Real.sqrt (7 / 2)) (p : ℝ × ℝ) (θ : ℝ) :
    waveTrace (waveEntry D K (P.potential K) i) p θ = 0 := by
  have t := (h.trace K i hk p θ).nonneg 0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (neg_nonneg.mp t) (sq_nonneg _)))

end WaveChecks
end
end AlpogeBuckmaster.Translation.AssemblyPotential
