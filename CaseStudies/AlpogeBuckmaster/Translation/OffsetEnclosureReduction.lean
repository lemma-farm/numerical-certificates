import Translation.OffsetEnclosureView
import Translation.ReductionAdjoint

namespace AlpogeBuckmaster.Translation.ReductionOffset
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open Breakdown.CellLayerSystem
open private baseArgs_eval pull_mem from Translation.AppendBlock
noncomputable section

abbrev count (s : ReductionAdjoint.Layout n) := ReductionAdjoint.parameters s
abbrev width (s : ReductionAdjoint.Layout n) :=
  ReductionAdjoint.width s + AdjointEnclosure.blockWidth (ReductionAdjoint.enclosure s)
abbrev Data (s : ReductionAdjoint.Layout n) (m : ℕ) := OffsetEnclosure.ExtendedData s.base.base m (width s)

def reductionView (s : ReductionAdjoint.Layout n) :
    TensorMap [ReductionAdjoint.Data s] [ReductionCandidate.Data s.base.base] :=
  (AppendBlock.prefixMap (ReductionAdjoint.width s) (AdjointEnclosure.blockWidth (ReductionAdjoint.enclosure s))).pipeMaps <|
  (AppendBlock.prefixMap (FrozenEnclosureCandidate.potentialsWidth s.base)
    (FrozenEnclosureCandidate.blockWidth s.base.base)).pipeMaps
    (AppendBlock.prefixMap (LinkedPotentials.width s.base) s.base.extraWidth)

def certificate (s : ReductionAdjoint.Layout n) (m : ℕ) :
    Certificate (Data s m) (ReductionAdjoint.Tests s) :=
  OffsetEnclosure.extend s.base.base m (ReductionAdjoint.certificate s) (reductionView s)

def baseData (s : ReductionAdjoint.Layout n) (m : ℕ) (w : Tensor (Data s m)) : Tensor (ReductionAdjoint.Data s) :=
  OffsetEnclosure.extendedBase s.base.base m w

def baseWitness (s : ReductionAdjoint.Layout n) (m : ℕ) (w : (certificate s m).witness) :
    (ReductionAdjoint.certificate s).witness :=
  OffsetEnclosure.extendedBaseWitness s.base.base m (ReductionAdjoint.certificate s) (reductionView s) w

private theorem reductionView_read (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s)) :
    PotentialEntry.read (reductionView s) w = ReductionAdjoint.reductionData s w := by
  simp only [reductionView, PotentialEntry.read_pipe]
  rfl

attribute [local irreducible] Region.Mem

private theorem reduction_positive (b : InstantiationCandidate.Layout n) (w : Tensor (ReductionCandidate.Data b))
    (xs : Tuple Tensor (ReferenceInstantiation.Tests b))
    (valid : (ReductionCandidate.certificate b).premise.Mem w xs) : ∀ o, 0 < xs.get .here o := by
  unfold ReductionCandidate.certificate AppendBlock.certificate at valid
  have ref := (pull_mem _ _ _ _ _ _ (baseArgs_eval w xs)).1 valid
  unfold ReferenceInstantiation.certificate at ref
  have inst := (pull_mem _ _ _ _ _ _ (baseArgs_eval _ xs)).1 ref
  unfold InstantiationCandidate.certificate AppendBlock.certificate at inst
  have adj := (pull_mem _ _ _ _ _ _ (baseArgs_eval _ xs)).1 inst
  cases xs with | cons ε ts =>
  unfold AdjointCandidate.certificate Region.Mem at adj
  change (∀ o : Coord [], 0 < ε o) ∧ True at adj
  exact adj.1

/-- Project the one cumulative witness to the exact offset-tail certificate. -/
def offsetWitness (s : ReductionAdjoint.Layout n) (m : ℕ) (w : (certificate s m).witness) :
    (OffsetEnclosure.candidate s.base.base m).witness := by
  let base := baseWitness s m w
  let frozen := ReductionAdjoint.baseWitness s base
  let linked := FrozenEnclosureCandidate.potentialWitness s.base frozen
  let red := LinkedPotentials.baseWitness s.base linked
  have same : red.val = OffsetEnclosure.viewedBase s.base.base m (reductionView s) w.val :=
    (reductionView_read s base.val).symm
  refine OffsetEnclosure.extendedWitness s.base.base m (ReductionAdjoint.certificate s) (reductionView s) w red same ?_
  intro xs hp
  have pos := reduction_positive s.base.base red.val xs hp
  have admissible := ReductionAdjoint.positive_premise s base.val xs pos
  exact (pull_mem _ _ _ _ _ _ (baseArgs_eval (a := ReductionAdjoint.width s)
    (b := AdjointEnclosure.blockWidth (ReductionAdjoint.enclosure s)) base.val xs)).2 admissible

theorem offsetWitness_data (s : ReductionAdjoint.Layout n) (m : ℕ) (w : (certificate s m).witness) :
    (offsetWitness s m w).val = OffsetEnclosure.extensionData s.base.base m (reductionView s) w.val := rfl

def entriesInput (s : ReductionAdjoint.Layout n) (m : ℕ) (w : Tensor (Data s m)) (B : ReductionEntries (count s)) :=
  OffsetEnclosure.updateEntries s.base.base m
    (OffsetEnclosure.extensionData s.base.base m (reductionView s) w) B

def reduction (s : ReductionAdjoint.Layout n) (m : ℕ) (w : Tensor (Data s m)) (B : ReductionEntries (count s)) :=
  ReductionAdjoint.reduction s (baseData s m w) (entriesInput s m w B)

/-- Install the offset charges in the same input to the adjoint-link decoder
that supplies the paper's period, multiplier, and total adjoint offsets. -/
def decodedData (s : ReductionAdjoint.Layout n) (m : ℕ) (w : Tensor (Data s m)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (count s) C nE nM) (size : D.mesh.count = n) (B : ReductionEntries (count s)) :=
  ReductionAdjoint.decodedData s (baseData s m w) reps D size (entriesInput s m w B)

private theorem fields_eq (s : ReductionAdjoint.Layout n) (m : ℕ) (w : Tensor (Data s m))
    (B : ReductionEntries (count s)) :
    let a := OffsetEnclosure.decodedEntries s.base.base m
      (OffsetEnclosure.extensionData s.base.base m (reductionView s) w) B
    let b := reduction s m w B
    a.profile = b.profile ∧ a.adjointFields = b.adjointFields ∧ a.offset = b.offset := by
  intro a b
  have same : OffsetEnclosure.baseData s.base.base m
      (OffsetEnclosure.extensionData s.base.base m (reductionView s) w) =
      ReductionAdjoint.reductionData s (baseData s m w) := by
    rw [OffsetEnclosure.extensionData_base]
    exact reductionView_read s (baseData s m w)
  simp only [a, b, OffsetEnclosure.decodedEntries, reduction, entriesInput, same]
  exact ⟨rfl,rfl,rfl⟩

/-- The paper's far-adjoint norm bound for the cumulative reduction bundle. -/
theorem farAdjoint (s : ReductionAdjoint.Layout n) (m : ℕ) (w : (certificate s m).witness)
    (B : ReductionEntries (count s)) (j : Fin (count s))
    (hj : (OffsetEnclosure.shiftLayout s.base.base).adjoint j = true)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (f : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs f.val) :
    let b := reduction s m w.val B
    0 ≤ b.offset.farAdjoint j ∧
      periodLIntegral (fun t y => if b.profile.matchRadius < ‖y‖ then
        ‖shapeInfoField b.adjointFields.params (b.adjointFields.field j) t y‖ ^ 2 else 0) ≤
        ENNReal.ofReal ((b.offset.farAdjoint j)^2) := by
  have far := OffsetEnclosure.farAdjoint_of_decodedEntries s.base.base m (offsetWitness s m w) B j hj agree
  dsimp only at far ⊢
  obtain ⟨profile, adjoint, entries⟩ := fields_eq s m w.val B
  change (OffsetEnclosure.decodedEntries s.base.base m (offsetWitness s m w).val B).profile = _ at profile
  change (OffsetEnclosure.decodedEntries s.base.base m (offsetWitness s m w).val B).adjointFields = _ at adjoint
  change (OffsetEnclosure.decodedEntries s.base.base m (offsetWitness s m w).val B).offset = _ at entries
  rwa [profile, adjoint, entries] at far

end
end AlpogeBuckmaster.Translation.ReductionOffset
