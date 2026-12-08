import Translation.AssemblyRowFunctionalBudgets
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.AssemblyRows

open Breakdown.CertCell Assembly NumericalCertificates RealNode
open AssemblyElimination (weakTable positiveTable)
open private marginTable memberMargin groupCoverMargin from Translation.AssemblyRowFunctionalBudgets
open private gate gate_fin from Auxiliary.AssemblyEliminationChecks

noncomputable section

private theorem weakMargins_of_nonneg {I : Type} [Fintype I] {f : I → ℝ}
    (h : ∀ i, 0 ≤ f i) : WeakMargins f := by
  intro xs hp
  cases xs with
  | cons slack rest =>
    cases rest
    have hslack : ∀ o, 0 < slack o := hp.1
    refine ⟨?_, trivial⟩
    intro o
    let ε : Coord [] := fun j => j.elim0
    suffices 0 < marginTable f (vecCoord (o 0)) + slack ε by
      change 0 < ∑ u : Coord [Fintype.card I], ∑ s : Coord [],
        (marginTable f u + slack s) * gate (o 0).val (u 0).val
      have hs (s : Coord []) : slack s = slack ε :=
        congrArg slack (funext (fun j => j.elim0))
      rw [sumVector]
      let i : Fin (Fintype.card I) := o 0
      change 0 < ∑ j : Fin (Fintype.card I), ∑ s : Coord [],
        (marginTable f (vecCoord j) + slack s) * gate i.val j.val
      rw [Finset.sum_eq_single i]
      · simpa [hs, Fintype.sum_unique, gate_fin] using this
      · intro j _ hj
        simp [gate_fin, Ne.symm hj]
      · simp
    exact add_pos_of_nonneg_of_pos (h _) (hslack ε)

private theorem weakMargins_restrict {I J : Type} [Fintype I] [Fintype J] {f : I → ℝ}
    (h : WeakMargins f) (j : J → I) : WeakMargins (fun x => f (j x)) :=
  weakMargins_of_nonneg fun x => h.nonneg (j x)

private theorem strictMargins_restrict {I J : Type} [Fintype I] [Fintype J] {f : I → ℝ}
    (h : StrictMargins f) (j : J → I) : StrictMargins (fun x => f (j x)) := by
  refine ⟨?_, trivial⟩
  intro o
  exact h.pos (j ((Fintype.equivFin J).symm (o 0)))

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

inductive RowWeakFamily
  | actuator | leak | strainPair | leakWeight | box | band
  deriving DecidableEq

instance : Fintype RowWeakFamily :=
  ⟨{.actuator, .leak, .strainPair, .leakWeight, .box, .band}, fun kind => by cases kind <;> simp⟩

abbrev RowWeakAxis (A : AssemblyEntry D R) (K : Fin D.mesh.count) : RowWeakFamily → Type
  | .actuator => Fin 2
  | .leak => (A.blocks K).leakModes × Bool
  | .strainPair => ↥(D.mesh.resolved K ∩ R.pairSlackLabels K)
  | .leakWeight => D.mesh.tested K
  | .box => D.mesh.resolved K × Bool
  | .band => D.mesh.band K × Bool

instance {A : AssemblyEntry D R} {K : Fin D.mesh.count} (kind : RowWeakFamily) :
    Fintype (RowWeakAxis A K kind) := by
  cases kind <;> infer_instance

abbrev RowWeakIndex (A : AssemblyEntry D R) := Σ K kind, RowWeakAxis A K kind

/-- Charges on the actual flagged, tested, resolved and band labels of the common cell entry. -/
def rowWeakResiduals (A : AssemblyEntry D R) (P : CouplingEntries D R) : RowWeakIndex A → ℝ
  | ⟨K, .actuator, i⟩ =>
    ![(A.blocks K).actuatorErr,
      (A.blocks K).rowKappaCost - (A.blocks K).actuatorCost * (A.blocks K).actuatorErr] i
  | ⟨K, .leak, (ι, false)⟩ => (A.blocks K).leakCurl ι.1 - curlLeakDemand A P K ι.1
  | ⟨K, .leak, (ι, true)⟩ => (A.blocks K).leakVel ι.1 - velocityLeakDemand A P K ι.1
  | ⟨K, .strainPair, ι⟩ => (R.leaves K).boxStrain ι.1 - R.pairSlackWeight K ι.1
  | ⟨K, .leakWeight, ι⟩ => 1 - rowLeakBudget A P K ι.1
  | ⟨K, .box, (ι, false)⟩ => (R.leaves K).boxCurl ι.1 - curlRowDemand A K ι.1
  | ⟨K, .box, (ι, true)⟩ => (R.leaves K).boxVelocity ι.1 - velocityBoxDemand A K ι.1
  | ⟨K, .band, (ι, false)⟩ => (A.blocks K).bandCurlAllowance ι.1 - curlRowDemand A K ι.1
  | ⟨K, .band, (ι, true)⟩ => (A.blocks K).bandVelAllowance ι.1 - velocityRowDemand A K ι.1

inductive RowStrictFamily
  | costs | pairSlack | frequency | partners | harmonic | sources
  deriving DecidableEq

instance : Fintype RowStrictFamily :=
  ⟨{.costs, .pairSlack, .frequency, .partners, .harmonic, .sources}, fun kind => by cases kind <;> simp⟩

abbrev RowStrictAxis (P : CouplingEntries D R) (K : Fin D.mesh.count) : RowStrictFamily → Type
  | .costs => Fin 5
  | .pairSlack => R.pairSlackLabels K
  | .frequency => D.mesh.tested K
  | .partners => Σ g : Fin (P.potential K).groupCount, ↥((P.potential K).rowPartners g)
  | .harmonic => D.mesh.tested K × modelLabels D K
  | .sources => deactSources D K (P.potential K)

instance {P : CouplingEntries D R} {K : Fin D.mesh.count} (kind : RowStrictFamily) :
    Fintype (RowStrictAxis P K kind) := by
  cases kind <;> infer_instance

abbrev RowStrictIndex (P : CouplingEntries D R) := Σ K kind, RowStrictAxis P K kind

/-- Positivity and finite coverage share the same checked rows. Coverage outputs are zero or one. -/
def rowStrictResiduals (A : AssemblyEntry D R) (P : CouplingEntries D R) : RowStrictIndex P → ℝ
  | ⟨K, .costs, i⟩ => ![(A.blocks K).actuatorCost, (A.blocks K).errorCost, (A.blocks K).deactCost,
      (A.blocks K).longLowCost, (A.blocks K).longHighCost] i
  | ⟨K, .pairSlack, ι⟩ => R.pairSlackWeight K ι.1
  | ⟨K, .frequency, ι⟩ => (A.blocks K).freqCost ι.1
  | ⟨K, .partners, ⟨_, ι⟩⟩ => memberMargin (ι.1 ∈ (A.blocks K).leakModes)
  | ⟨K, .harmonic, (ι, α)⟩ => groupCoverMargin P K ι.1 α.1
  | ⟨K, .sources, ι⟩ => memberMargin (ι.1 ∈ (A.blocks K).leakModes)

/-- The two vectors are computed from the decoded blocks, coupling and leaf tables. -/
structure NativeRowBudgetChecks (A : AssemblyEntry D R) (P : CouplingEntries D R) : Prop where
  weak : WeakMargins (rowWeakResiduals A P)
  strict : StrictMargins (rowStrictResiduals A P)

theorem NativeRowBudgetChecks.sound {A : AssemblyEntry D R} {P : CouplingEntries D R}
    (h : NativeRowBudgetChecks A P) : RowBudgetChecks A P ∧ RowCoverChecks A P :=
  ⟨{
    leakCurl K := weakMargins_restrict h.weak fun ι => ⟨K, .leak, (ι, false)⟩
    leakVelocity K := weakMargins_restrict h.weak fun ι => ⟨K, .leak, (ι, true)⟩
    actuatorCost := strictMargins_restrict h.strict fun K => ⟨K, .costs, 0⟩
    actuatorErr := weakMargins_restrict h.weak fun K => ⟨K, .actuator, 0⟩
    actuatorKappa := weakMargins_restrict h.weak fun K => ⟨K, .actuator, 1⟩
    pairSlack K := strictMargins_restrict h.strict fun ι => ⟨K, .pairSlack, ι⟩
    boxStrainPair K := weakMargins_restrict h.weak fun ι => ⟨K, .strainPair, ι⟩
    costs K := strictMargins_restrict h.strict fun i : Fin 4 => ⟨K, .costs, i.succ⟩
    frequency K := strictMargins_restrict h.strict fun ι => ⟨K, .frequency, ι⟩
    leakBudget K := weakMargins_restrict h.weak fun ι => ⟨K, .leakWeight, ι⟩
    boxCurl K := weakMargins_restrict h.weak fun ι => ⟨K, .box, (ι, false)⟩
    boxVelocity K := weakMargins_restrict h.weak fun ι => ⟨K, .box, (ι, true)⟩
    bandCurl K := weakMargins_restrict h.weak fun ι => ⟨K, .band, (ι, false)⟩
    bandVelocity K := weakMargins_restrict h.weak fun ι => ⟨K, .band, (ι, true)⟩ },
  {
    partners K g := strictMargins_restrict h.strict fun ι => ⟨K, .partners, ⟨g, ι⟩⟩
    harmonic K := strictMargins_restrict h.strict fun p => ⟨K, .harmonic, p⟩
    sources K := strictMargins_restrict h.strict fun ι => ⟨K, .sources, ι⟩ }⟩

end
end AlpogeBuckmaster.Translation.AssemblyRows
