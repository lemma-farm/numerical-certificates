import Certificate.ReductionDefectPairing
import Translation.ReductionDefectEnergy
import Translation.ReductionActuatorPairingOn
import Translation.ReductionActuatorPairingBound

namespace AlpogeBuckmaster.Translation.ReductionDefectPairing

open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation
open ReductionAdjoint (Layout parameters)
open private baseArgs_eval pull_mem from Translation.AppendBlock
open private prefix_premise from Translation.ReductionDefectEnergy
noncomputable section

attribute [local irreducible] Region.Mem

private theorem slack_of_reduction_premise (s : Layout n) (v : Tensor (ReductionAdjoint.Data s))
    (x : Tuple Tensor (Tests s)) (h : (ReductionAdjoint.certificate s).premise.Mem v x) :
    ∀ o : Coord [], 0 < x.get .here o := by
  let f := ReductionAdjoint.baseData s v
  let p := FrozenEnclosureCandidate.potentialData s.base f
  let r := LinkedPotentials.baseData s.base p
  let i := ReductionCandidate.reference s.base.base r
  let c := ReferenceInstantiation.baseData s.base.base i
  let a := InstantiationCandidate.baseData s.base.base c
  have hf : (FrozenEnclosureCandidate.certificate s.base).premise.Mem f x :=
    (pull_mem _ _ _ _ _ _ (baseArgs_eval (a := ReductionAdjoint.width s)
      (b := AdjointEnclosure.blockWidth (ReductionAdjoint.enclosure s)) v x)).mp h
  have hp : (LinkedPotentials.certificate s.base).premise.Mem p x :=
    (pull_mem _ _ _ _ _ _ (baseArgs_eval (a := FrozenEnclosureCandidate.potentialsWidth s.base)
      (b := FrozenEnclosureCandidate.blockWidth s.base.base) f x)).mp hf
  have hr : (ReductionCandidate.certificate s.base.base).premise.Mem r x :=
    (pull_mem _ _ _ _ _ _ (baseArgs_eval (a := LinkedPotentials.width s.base) (b := s.base.extraWidth) p x)).mp hp
  have hi : (ReferenceInstantiation.certificate s.base.base).premise.Mem i x :=
    (pull_mem _ _ _ _ _ _ (baseArgs_eval (a := ReductionCandidate.width s.base.base)
      (b := ReductionCandidate.linksWidth s.base.base) r x)).mp hr
  have hc : (InstantiationCandidate.certificate s.base.base).premise.Mem c x :=
    (pull_mem _ _ _ _ _ _ (baseArgs_eval (a := ReferenceInstantiation.width s.base.base)
      (b := ReferenceInstantiation.scaledWidth s.base.base) i x)).mp hi
  have ha : (AdjointCandidate.certificate s.base.base.base).premise.Mem a x :=
    (pull_mem _ _ _ _ _ _ (baseArgs_eval (a := InstantiationCandidate.width s.base.base)
      (b := InstantiationCandidate.pressureWidth s.base.base) c x)).mp hc
  cases x with | cons ε tail =>
  unfold Region.Mem at ha
  exact ha.1

def baseWitness (s : Layout n) (eval : ReductionDefectEnergy.Eval s) (degree : ℕ)
    (w : (certificate s eval degree).witness) : (ReductionDefectEnergy.certificate s eval).witness :=
  ReductionActuatorPairing.parentWitness s degree (reductionInput s)
    (ReductionDefectEnergy.certificate s eval) w

def budgetWitness (s : Layout n) (eval : ReductionDefectEnergy.Eval s) (degree : ℕ)
    (w : (certificate s eval degree).witness) : (ReductionScalarBudgets.certificate s).witness :=
  ReductionDefectEnergy.baseWitness s eval (baseWitness s eval degree w)

def scalarWitness (s : Layout n) (eval : ReductionDefectEnergy.Eval s) (degree : ℕ)
    (w : (certificate s eval degree).witness) : (ReductionScalars.certificate s).witness :=
  ReductionScalarBudgets.baseWitness s (budgetWitness s eval degree w)

theorem reductionInput_read (s : Layout n) (w : Tensor (ReductionDefectEnergy.Data s)) :
    PotentialEntry.read (reductionInput s) w =
      ReductionScalars.baseData s (ReductionScalarBudgets.baseData s (ReductionDefectEnergy.baseData s w)) := by
  simp only [reductionInput, PotentialEntry.read_pipe]
  rfl

def pairingWitness (s : Layout n) (eval : ReductionDefectEnergy.Eval s) (degree : ℕ)
    (w : (certificate s eval degree).witness) :
    (ReductionActuatorPairing.extend s degree (ReductionAdjoint.certificate s)).witness := by
  let u := ReductionScalars.baseWitness s (scalarWitness s eval degree w)
  refine ReductionActuatorPairing.projectedWitness s degree (reductionInput s)
    (ReductionDefectEnergy.certificate s eval) w (ReductionAdjoint.certificate s) u ?_ ?_
  · exact (reductionInput_read s (baseWitness s eval degree w).val).symm
  · intro x hx
    have pos := slack_of_reduction_premise s u.val x hx
    let v := (baseWitness s eval degree w).val
    have h := prefix_premise s (ReductionDefectEnergy.baseData s v) x pos
    exact (pull_mem _ _ _ _ _ _ (baseArgs_eval (a := ReductionDefectEnergy.prefixWidth s)
      (b := ReductionDefectEnergy.m s+2) v x)).mpr h

theorem pairingWitness_base (s : Layout n) (eval : ReductionDefectEnergy.Eval s) (degree : ℕ)
    (w : (certificate s eval degree).witness) :
    ReductionActuatorPairing.baseData s degree (pairingWitness s eval degree w).val =
      ReductionScalars.baseData s (scalarWitness s eval degree w).val :=
  (ReductionActuatorPairing.pairingData_base s degree (reductionInput s) w.val).trans
    (reductionInput_read s (baseWitness s eval degree w).val)

/-- The pairing uses the exact actuator, frame and adjoint of the common
reduction data after installing the scalar table. -/
def pairingChecks (s : Layout n) (eval : ReductionDefectEnergy.Eval s) (degree : ℕ)
    (w : (certificate s eval degree).witness)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) C nE nM)
    (count : D.mesh.count = n) (B : ReductionEntries (parameters s))
    (i j : Fin (parameters s)) :
    let v := (scalarWitness s eval degree w).val
    let p := ReductionScalars.baseData s v
    let d := (ReductionScalars.coreData s v reps D count B).cert
    let Z := (ReductionAdjoint.reduction s p B).adjointFields
    let cap := ReductionActuatorPairing.cap s degree (pairingWitness s eval degree w).val i j
    j ∈ d.adjointSet → OffsetEnclosure.PairingChecks degree (ReductionActuatorPairing.radius s p)
      (d.frame i j) cap (d.actuator i) (shapeInfoField Z.params (Z.field j)) := by
  intro v p d Z cap active
  let wpair := pairingWitness s eval degree w
  let U := CertificateScalars.ambientData (ReductionScalars.shape s) (ReductionScalars.shapeData s v) D
  have hbase : ReductionActuatorPairing.baseData s degree wpair.val = p := pairingWitness_base s eval degree w
  have ha : j ∈ (ReductionAdjoint.decodedData s (ReductionActuatorPairing.baseData s degree wpair.val) reps U count B).cert.adjointSet := by
    rw [hbase]
    exact active
  have h := ReductionActuatorPairing.pairingChecks_of_reduction s degree wpair agree reps U count B i j ha
  dsimp only at h
  rw [hbase] at h
  exact h

end
end AlpogeBuckmaster.Translation.ReductionDefectPairing
