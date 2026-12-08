import Certificate.InstanceData
import Translation.InstanceData
import Translation.GivenCandidateData

namespace AlpogeBuckmaster.Translation.InstanceData
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open RowActuators (Layout)
open ShapeCandidate (Data Tests)
noncomputable section

/-- The actuator labels come from the compact member lists of the packed
candidate. Neither amplitudes nor the points used to test them alter the labels. -/
def candidateModes (s : Layout n) (jmax : ℕ) (eps : Fin nE → Finset (ℤ × ℤ))
    (mu : Fin nM → Finset (ℤ × ℤ)) : ModeLayout s.rowShift.shift.chart.parameters nE nM :=
  ⟨ProfileKey.azimuthOrder, jmax,
    fun i => fieldModes ((s.actuator i).members.map ProfileField.CompactMember.rep), eps, mu⟩

theorem candidate_actuatorModes (s : Layout n) (w : Tensor (Data s))
    (X : Instance.InstanceData s.rowShift.shift.chart.parameters C nE nM)
    (eps : Fin nE → Finset (ℤ × ℤ)) (mu : Fin nM → Finset (ℤ × ℤ)) :
    (GivenCandidate.instanceData s w X).actuatorModes = (candidateModes s X.actuatorRange eps mu).actuators := by
  funext i
  let members := (s.actuator i).members.map ProfileField.CompactMember.rep
  let c := (s.actuator i).chart
  let v := (((RowActuators.supportLayout s).field i).eval (.cons (ShapeCandidate.baseData s w) .nil)).get .here
  change labelsOf (ProfileField.givenJets c members v).model = fieldModes members
  exact fieldModes_eq c members v

attribute [local irreducible] Region.Mem

def cellWitness (s : Layout n) (m : ModeLayout s.rowShift.shift.chart.parameters nE nM)
    (w : (certificate s m).witness) : (CellConstants.certificate s).witness :=
  ⟨w.val, fun xs hp => ((Region.inter_mem _ _ _ _).mp (w.property xs hp)).1⟩

def modeWitness (s : Layout n) (m : ModeLayout s.rowShift.shift.chart.parameters nE nM)
    (w : (certificate s m).witness) : (modeCertificate (Data s) m).witness := by
  refine ⟨w.val, ?_⟩
  intro ts ht
  cases ts with | cons ε tail =>
    cases tail
    let xs : Tuple Tensor (Tests s) := .cons ε (.cons (fun _ => 0) (.cons (fun _ => 0)
      (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) .nil)))))))
    have hp : (certificate s m).premise.Mem w.val xs := by
      unfold Region.Mem at ht ⊢
      exact ht
    have h := ((Region.inter_mem _ _ _ _).mp (w.property xs hp)).2
    unfold Region.Mem at h ⊢
    rw [TensorMap.pipeMaps_eval] at h
    exact h

theorem candidate_modes_valid (s : Layout n) (jmax : ℕ)
    (eps : Fin nE → Finset (ℤ × ℤ)) (mu : Fin nM → Finset (ℤ × ℤ))
    (w : (certificate s (candidateModes s jmax eps mu)).witness) :
    (candidateModes s jmax eps mu).Valid :=
  modeValid_of_witness _ (modeWitness s _ w)

end
end AlpogeBuckmaster.Translation.InstanceData
