import Translation.AssemblyRowFunctionalBudgets

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open Breakdown.CertCell Assembly CellCalculus
open AssemblyRows (WeakMargins StrictMargins)

noncomputable section
variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}

private def gradCost : ℝ := 3 / (2 * Real.sqrt 2)

def localCurl {V : Type} (P : PotentialData V) (ι : ℤ × ℤ) : ℝ :=
  P.epsStrain + longFactor P ι * P.longStrain

def localGrad {V : Type} (P : PotentialData V) (ι : ℤ × ℤ) : ℝ :=
  P.epsGrad + longFactor P ι * P.longGrad

def bandCurlDemand (A : AssemblyEntry D R) (P : CouplingEntries D R)
    (K : Fin D.mesh.count) (ι : ℤ × ℤ) : ℝ :=
  let q := P.potential K
  localCurl q ι + q.highStrain / q.youngCurl + (A.blocks K).bandCurlAllowance ι

def bandGradDemand (A : AssemblyEntry D R) (P : CouplingEntries D R)
    (K : Fin D.mesh.count) (ι : ℤ × ℤ) : ℝ :=
  let q := P.potential K
  (⨆ j : Fin 9, (A.blocks K).bandWeight ι ⟨j.val, by omega⟩) +
    gradCost * (localGrad q ι * q.epsLength + q.highGrad / q.youngVel) +
    (if ι ∈ R.pairSlackLabels K then R.pairSlackWeight K ι else 0)

def bandVelDemand (A : AssemblyEntry D R) (P : CouplingEntries D R)
    (K : Fin D.mesh.count) (ι : ℤ × ℤ) : ℝ :=
  let q := P.potential K
  (⨆ j : Fin 3, (A.blocks K).bandWeight ι ⟨9 + j.val, by omega⟩) +
    gradCost * (localGrad q ι / q.length + q.highGrad / q.youngStrain) +
    (A.blocks K).bandVelAllowance ι

/-- Tested margins read the same error, charge, and assembly fields that occur
in the paper's potential budgets. -/
structure LocalChecks (A : AssemblyEntry D R) (P : CouplingEntries D R) : Prop where
  strict : ∀ K, let q := P.potential K
    StrictMargins (![q.length, q.epsLength, q.youngCurl, q.youngStrain, q.youngVel, q.longBalance] : Fin 6 → ℝ)
  weak : ∀ K, let q := P.potential K
    WeakMargins (![q.epsStrain, q.epsGrad, q.longStrain, q.longGrad,
      q.highStrain - (D.modelErrors K).strainHigh, q.highGrad - (D.modelErrors K).vorticityGradHigh,
      q.longStrain - (R.long K).errStrain, q.longGrad - (R.long K).errVorticityGrad,
      (R.long K).cut - (q.longCut : ℝ),
      q.epsStrain - (D.modelErrors K).strain, q.epsGrad - (D.modelErrors K).vorticityGrad] : Fin 11 → ℝ)
  balance : ∀ K (ι : D.mesh.resolved K), let q := P.potential K
    StrictMargins (![q.strainBalance ι.1, q.velBalance ι.1] : Fin 2 → ℝ)
  groupStrict : ∀ K, StrictMargins (P.potential K).groupBalance
  groupWeak : ∀ K i, let q := P.potential K
    WeakMargins (![q.groupStrain i, q.groupGrad i,
      -((q.groupKappa i - Real.sqrt (7 / 2)) * (q.groupKappa i - Real.sqrt (9 / 2))) ^ 2] : Fin 3 → ℝ)
  resolved : ∀ K (ι : D.mesh.resolved K), let q := P.potential K
    let b := A.blocks K
    let l := R.leaves K
    let i := ι.1
    WeakMargins (![b.potentialStrainCost i - (l.strainAbsorb i + q.strainBalance i +
        rHatMax D K * (2 * q.highStrain / q.youngCurl + gradCost * q.highGrad / q.youngVel)),
      b.potentialVelCost i - (l.velocityAbsorb i + q.velBalance i +
        rHatMax D K * (gradCost * q.highGrad / q.youngStrain)),
      b.potentialCurlCost i - l.curlAbsorb i,
      l.boxPairCurl i - localCurl q i,
      l.boxPairStrain i - gradCost * (localGrad q i * q.epsLength),
      l.boxPairVelocity i - gradCost * (localGrad q i / q.length)] : Fin 6 → ℝ)
  allowance : ∀ K (ι : D.mesh.band K),
    WeakMargins (![(A.blocks K).bandCurlAllowance ι.1, (A.blocks K).bandVelAllowance ι.1] : Fin 2 → ℝ)
  band : ∀ K (ι : D.mesh.band K), ∀ p ∈ (D.mesh.box K).rect,
    let r := R.entryCharges K ι.1
    WeakMargins (![r.curlCharge p - bandCurlDemand A P K ι.1,
      r.gradCharge p - bandGradDemand A P K ι.1, r.velCharge p - bandVelDemand A P K ι.1] : Fin 3 → ℝ)

namespace LocalChecks

variable {A : AssemblyEntry D R} {P : CouplingEntries D R} (h : LocalChecks A P)
include h

theorem balance_pos (K : Fin D.mesh.count) (ι : D.mesh.resolved K) :
    0 < (P.potential K).strainBalance ι.1 ∧ 0 < (P.potential K).velBalance ι.1 :=
  ⟨(h.balance K ι).pos 0, (h.balance K ι).pos 1⟩

theorem group_pos (K : Fin D.mesh.count) (i : Fin (P.potential K).groupCount) :
    0 < (P.potential K).groupBalance i ∧ 0 ≤ (P.potential K).groupStrain i ∧
      0 ≤ (P.potential K).groupGrad i :=
  ⟨(h.groupStrict K).pos i, (h.groupWeak K i).nonneg 0, (h.groupWeak K i).nonneg 1⟩

theorem length_pos (K : Fin D.mesh.count) : 0 < (P.potential K).length := (h.strict K).pos 0
theorem eps_length_pos (K : Fin D.mesh.count) : 0 < (P.potential K).epsLength := (h.strict K).pos 1

theorem group_kappa (K : Fin D.mesh.count) (i : Fin (P.potential K).groupCount) :
    (P.potential K).groupKappa i = Real.sqrt (7 / 2) ∨
      (P.potential K).groupKappa i = Real.sqrt (9 / 2) := by
  have test : 0 ≤ -(((P.potential K).groupKappa i - Real.sqrt (7 / 2)) *
      ((P.potential K).groupKappa i - Real.sqrt (9 / 2))) ^ 2 := (h.groupWeak K i).nonneg 2
  have sq := le_antisymm (neg_nonneg.mp test) (sq_nonneg _)
  exact (mul_eq_zero.mp (sq_eq_zero_iff.mp sq)).imp sub_eq_zero.mp sub_eq_zero.mp

theorem eps_nonneg (K : Fin D.mesh.count) :
    0 ≤ (P.potential K).epsStrain ∧ 0 ≤ (P.potential K).epsGrad :=
  ⟨(h.weak K).nonneg 0, (h.weak K).nonneg 1⟩

theorem cost_strain (K : Fin D.mesh.count) (ι : D.mesh.resolved K) :
    let q := P.potential K
    (R.leaves K).strainAbsorb ι.1 + q.strainBalance ι.1 +
        rHatMax D K * (2 * q.highStrain / q.youngCurl + gradCost * q.highGrad / q.youngVel)
      ≤ (A.blocks K).potentialStrainCost ι.1 :=
  sub_nonneg.mp ((h.resolved K ι).nonneg 0)

theorem cost_vel (K : Fin D.mesh.count) (ι : D.mesh.resolved K) :
    let q := P.potential K
    (R.leaves K).velocityAbsorb ι.1 + q.velBalance ι.1 +
        rHatMax D K * (gradCost * q.highGrad / q.youngStrain)
      ≤ (A.blocks K).potentialVelCost ι.1 :=
  sub_nonneg.mp ((h.resolved K ι).nonneg 1)

theorem cost_curl (K : Fin D.mesh.count) (ι : D.mesh.resolved K) :
    (R.leaves K).curlAbsorb ι.1 ≤ (A.blocks K).potentialCurlCost ι.1 :=
  sub_nonneg.mp ((h.resolved K ι).nonneg 2)

theorem high_ge (K : Fin D.mesh.count) :
    (D.modelErrors K).strainHigh ≤ (P.potential K).highStrain ∧
      (D.modelErrors K).vorticityGradHigh ≤ (P.potential K).highGrad :=
  ⟨sub_nonneg.mp ((h.weak K).nonneg 4), sub_nonneg.mp ((h.weak K).nonneg 5)⟩

theorem young_pos (K : Fin D.mesh.count) :
    0 < (P.potential K).youngCurl ∧ 0 < (P.potential K).youngStrain ∧ 0 < (P.potential K).youngVel :=
  ⟨(h.strict K).pos 2, (h.strict K).pos 3, (h.strict K).pos 4⟩

theorem band_charges (K : Fin D.mesh.count) (ι : D.mesh.band K) (p : ℝ × ℝ)
    (hp : p ∈ (D.mesh.box K).rect) :
    bandCurlDemand A P K ι.1 ≤ (R.entryCharges K ι.1).curlCharge p ∧
    bandGradDemand A P K ι.1 ≤ (R.entryCharges K ι.1).gradCharge p ∧
    bandVelDemand A P K ι.1 ≤ (R.entryCharges K ι.1).velCharge p :=
  ⟨sub_nonneg.mp ((h.band K ι p hp).nonneg 0),
    sub_nonneg.mp ((h.band K ι p hp).nonneg 1), sub_nonneg.mp ((h.band K ι p hp).nonneg 2)⟩

theorem eps_box (K : Fin D.mesh.count) (ι : D.mesh.resolved K) :
    let q := P.potential K
    localCurl q ι.1 ≤ (R.leaves K).boxPairCurl ι.1 ∧
    gradCost * (localGrad q ι.1 * q.epsLength) ≤ (R.leaves K).boxPairStrain ι.1 ∧
    gradCost * (localGrad q ι.1 / q.length) ≤ (R.leaves K).boxPairVelocity ι.1 :=
  ⟨sub_nonneg.mp ((h.resolved K ι).nonneg 3), sub_nonneg.mp ((h.resolved K ι).nonneg 4),
    sub_nonneg.mp ((h.resolved K ι).nonneg 5)⟩

theorem long_ge (K : Fin D.mesh.count) :
    (R.long K).errStrain ≤ (P.potential K).longStrain ∧
      (R.long K).errVorticityGrad ≤ (P.potential K).longGrad :=
  ⟨sub_nonneg.mp ((h.weak K).nonneg 6), sub_nonneg.mp ((h.weak K).nonneg 7)⟩

theorem long_cut (K : Fin D.mesh.count) : (P.potential K).longCut ≤ (R.long K).cut := by
  have test : ((P.potential K).longCut : ℝ) ≤ ((R.long K).cut : ℝ) :=
    sub_nonneg.mp ((h.weak K).nonneg 8)
  exact_mod_cast test

theorem long_pos (K : Fin D.mesh.count) :
    0 ≤ (P.potential K).longStrain ∧ 0 ≤ (P.potential K).longGrad ∧ 0 < (P.potential K).longBalance :=
  ⟨(h.weak K).nonneg 2, (h.weak K).nonneg 3, (h.strict K).pos 5⟩

theorem allowance_nonneg (K : Fin D.mesh.count) (ι : D.mesh.band K) :
    0 ≤ (A.blocks K).bandCurlAllowance ι.1 ∧ 0 ≤ (A.blocks K).bandVelAllowance ι.1 :=
  ⟨(h.allowance K ι).nonneg 0, (h.allowance K ι).nonneg 1⟩

theorem eps_ge (K : Fin D.mesh.count) :
    (D.modelErrors K).strain ≤ (P.potential K).epsStrain ∧
      (D.modelErrors K).vorticityGrad ≤ (P.potential K).epsGrad :=
  ⟨sub_nonneg.mp ((h.weak K).nonneg 9), sub_nonneg.mp ((h.weak K).nonneg 10)⟩

end LocalChecks
end
end AlpogeBuckmaster.Translation.AssemblyPotential
