import Translation.FrozenEnclosureBridge
import Translation.LinkedPotentials

namespace AlpogeBuckmaster.Translation.FrozenEnclosureCandidate
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell
open Breakdown.CertCell.GivenShape Breakdown.CertReduction
open Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation
open InstantiationCandidate (Layout Tests)
open ShiftEnclosure (packedEntry)
open private positive_premise from Translation.LinkedPotentials
open private shiftInput_eval from Translation.CellConstants

noncomputable section

attribute [local irreducible] Region.Mem ShiftEnclosure.referenceAt

abbrev parameters (s : LinkedPotentials.Layout n) := LinkedPotentials.parameters s

def potentialData (s : LinkedPotentials.Layout n) (w : Tensor (CandidateData s)) :
    Tensor (LinkedPotentials.Data s) :=
  baseData s.base w

def potentialWitness (s : LinkedPotentials.Layout n) (w : (certificate s).witness) :
    (LinkedPotentials.certificate s).witness :=
  baseWitness s.base (LinkedPotentials.certificate s) (potentialsShiftInput s) w

def shiftTable (s : LinkedPotentials.Layout n) (w : Tensor (CandidateData s)) :
    Tensor (ShiftEnclosure.Data (shiftLayout s.base)) :=
  shiftData s.base (potentialsShiftInput s) w

theorem shiftTable_eq (s : LinkedPotentials.Layout n) (w : Tensor (CandidateData s)) :
    shiftTable s w = InstantiationCandidate.shiftTable s.base
      (ReductionCandidate.core s.base (LinkedPotentials.baseData s (potentialData s w))) := by
  change PotentialEntry.read (potentialsShiftInput s) (potentialData s w) = _
  unfold potentialsShiftInput
  erw [PotentialEntry.read_pipe, PotentialEntry.read_pipe, PotentialEntry.read_pipe,
    PotentialEntry.read_pipe, PotentialEntry.read_pipe]
  change PotentialEntry.read (ShapeCandidate.shiftInput s.base.base.base) (AdjointCandidate.baseData s.base.base
    (InstantiationCandidate.baseData s.base
      (ReductionCandidate.core s.base (LinkedPotentials.baseData s (potentialData s w))))) = _
  erw [PotentialEntry.read, shiftInput_eval]
  rfl

private theorem potentials_admit (s : LinkedPotentials.Layout n) (w : Tensor (LinkedPotentials.Data s))
    (xs : Tuple Tensor (Tests s.base)) (hp : ∀ o : Coord [], 0 < xs.get .here o) :
    (LinkedPotentials.certificate s).premise.Mem w xs := by
  cases xs with | cons ε xs =>
    exact positive_premise s w ε xs hp

def shiftWitness (s : LinkedPotentials.Layout n) (w : (LinkedPotentials.certificate s).witness) :
    (ShiftEnclosure.certificate (shiftLayout s.base)).witness :=
  let red := LinkedPotentials.baseWitness s w
  let ref := AppendBlock.baseWitness (ReferenceInstantiation.certificate s.base)
    (AdjointLinks.coefficientBlock (parameters s)) red
  let cell := ReferenceInstantiation.cellWitness s.base ref
  let sh := CellConstants.shapeWitness s.base.base.base cell
  RowShift.shiftWitness s.base.base.base.rowShift
    (RowActuators.rowShiftWitness s.base.base.base (ShapeCandidate.baseWitness s.base.base.base sh))

def modelNumbers (s : LinkedPotentials.Layout n) (w : Tensor (CandidateData s)) : ModelFormNumbers :=
  FrozenEnclosure.decodeNumbers (shiftLayout s.base) (frozenData s.base (potentialsShiftInput s) w)

def withModelNumbers (s : LinkedPotentials.Layout n) (w : Tensor (CandidateData s))
    (B : ReductionEntries (parameters s)) : ReductionEntries (parameters s) :=
  {B with modelForm := modelNumbers s w}

def decodedData (s : LinkedPotentials.Layout n) (w : Tensor (CandidateData s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n) (B : ReductionEntries (parameters s)) :=
  LinkedPotentials.decodedData s (potentialData s w) reps
    (withModel s.base (shiftTable s w) D) count (withModelNumbers s w B)

def instanceData (s : LinkedPotentials.Layout n) (w : Tensor (CandidateData s))
    (X : Instance.InstanceData (parameters s) C nE nM) :=
  ReferenceInstantiation.instanceData s.base
    (ReductionCandidate.reference s.base (LinkedPotentials.baseData s (potentialData s w))) X

def numbers (s : LinkedPotentials.Layout n) (w : Tensor (CandidateData s)) (N : CoerciveNumbers) :=
  ReductionCandidate.numbers s.base (LinkedPotentials.baseData s (potentialData s w)) N

def reduction (s : LinkedPotentials.Layout n) (w : Tensor (CandidateData s)) (B : ReductionEntries (parameters s)) :=
  LinkedPotentials.reduction s (potentialData s w) (withModelNumbers s w B)

structure Checks (D : CellLayerData k C nE nM) (X : Instance.InstanceData k C nE nM)
    (N : CoerciveNumbers) (B : ReductionEntries k) : Prop extends LinkedPotentials.Checks D X N B where
  frozen_form : FrozenFormBounded D.cert B.modelForm

private theorem checks_of_base
    (s : LinkedPotentials.Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n)
    (X : Instance.InstanceData (parameters s) C nE nM) (N : CoerciveNumbers) (B : ReductionEntries (parameters s))
    (base : LinkedPotentials.Checks (decodedData s w.val reps D count B) (instanceData s w.val X)
      (numbers s w.val N) (reduction s w.val B)) :
    Checks (decodedData s w.val reps D count B) (instanceData s w.val X) (numbers s w.val N) (reduction s w.val B) := by
  let b := potentialWitness s w
  let shift := shiftWitness s b
  let d := decodedData s w.val reps D count B
  have shared : shiftTable s w.val = shift.val := shiftTable_eq s w.val
  refine ⟨base, ?_⟩
  refine frozenFormBounded_of_extended s.base (LinkedPotentials.certificate s) (potentialsShiftInput s) w
    (potentials_admit s (potentialData s w.val)) ?_ d.cert ?_ ?_ ?_
  · intro x hx
    change (ShiftEnclosure.certificate (shiftLayout s.base)).premise.Mem (shiftTable s w.val) x at hx
    change (ShiftEnclosure.certificate (shiftLayout s.base)).conclusion.Mem (shiftTable s w.val) x
    rw [shared] at hx ⊢
    exact shift.property x hx
  · intro q hq
    rfl
  · change packedEntry (InstantiationCandidate.shiftTable s.base
      (ReductionCandidate.core s.base (LinkedPotentials.baseData s (potentialData s w.val)))) 0
      ScalarField.weight.column = packedEntry (shiftTable s w.val) 0 ScalarField.weight.column
    rw [shiftTable_eq s w.val]
  · rfl

/-- The eight outer checks and the scaled reference share the original linked
potentials candidate, one frozen suffix, and one decoded cell data record. -/
theorem checks_of_witness
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (s : LinkedPotentials.Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n)
    (X : Instance.InstanceData (parameters s) C nE nM) (N : CoerciveNumbers) (B : ReductionEntries (parameters s)) :
    Checks (decodedData s w.val reps D count B) (instanceData s w.val X) (numbers s w.val N) (reduction s w.val B) := by
  let b : (LinkedPotentials.certificate s).witness :=
    ⟨potentialData s w.val, (potentialWitness s w).property⟩
  exact checks_of_base s w reps D count X N B
    (LinkedPotentials.checks_of_witness regularity agree s b reps
      (withModel s.base (shiftTable s w.val) D) count X N (withModelNumbers s w.val B))

end
end AlpogeBuckmaster.Translation.FrozenEnclosureCandidate
