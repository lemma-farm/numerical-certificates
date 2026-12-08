import Auxiliary.ReductionActuatorPairing
import Translation.ReductionActuatorPairingDecoded
import Auxiliary.OffsetEnclosurePairs
import Translation.OffsetPairingIntegrability
import Translation.ActuatorPairing

namespace AlpogeBuckmaster.Translation.ReductionActuatorPairing
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation Breakdown.CellLayerSystem
open OffsetEnclosure (scalar scalarCoord)
open ShiftEnclosure (vectorTensor)
open private dataMap from Certificate.AppendBlock
open private dataMap_eval from Auxiliary.OffsetEnclosureCandidate
open private one from Translation.AppendBlock
open private ballProjection ballScale from Certificate.OffsetEnclosurePairs
open private ballProjection_of_mem from Auxiliary.OffsetEnclosurePairs
open private gate from Auxiliary.StiffNorm
open private scalarPositive_iff from Translation.Offset
open private pointValue from Certificate.ReductionActuatorPairing

noncomputable section

private theorem ballProjection_zero :
    ballProjection.eval (.cons (scalar 0) (.cons (vectorTensor (0 : Space)) .nil)) =
      .cons (vectorTensor (0 : Space)) .nil := by
  let env : Tuple Tensor [R0,Vec 3] := .cons (scalar 0) (.cons (vectorTensor (0 : Space)) .nil)
  let sq := (ShiftEnclosure.normSq (.next .here)).eval env
  let scale := (ballScale (.next .here) .here).eval (.cons sq env)
  refine (one (ballProjection.eval env)).trans (congrArg (fun v => Tuple.cons v .nil) ?_)
  funext o
  change (∑ a : Coord [], ∑ v : Coord [3], scale a * (0 : ℝ) * gate (o 0) (v 0)) = 0
  simp

private theorem ballProjection_eq (r : ℝ) (y : Space) (hy : y ∈ Metric.closedBall (0 : Space) r) :
    ballProjection.eval (.cons (scalar r) (.cons (vectorTensor y) .nil)) =
      .cons (vectorTensor y) .nil := by
  have inside : ‖y‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
  rcases lt_or_eq_of_le ((norm_nonneg y).trans inside) with hr | hr
  · exact ballProjection_of_mem r y hr inside
  · have zero : y = 0 := norm_le_zero_iff.mp (hr.symm ▸ inside)
    rw [← hr, zero]
    exact ballProjection_zero

set_option maxHeartbeats 220000 in
private theorem ballSample_eval (s : ReductionAdjoint.Layout n) (m : ℕ) (w : Tensor (Data s m))
    (ε t : ℝ) (y : Space) (hy : y ∈ Metric.closedBall (0 : Space) (radius s (baseData s m w))) :
    (ballSample s m).eval (sampled s m w ε t y) = sampled s m w ε t y := by
  let b := baseData s m w
  let tail : Tuple Tensor [Block s m,R0,R0,Vec 3] :=
    .cons (packedBlock s m w) (.cons (scalar ε) (.cons (scalar t) (.cons (vectorTensor y) .nil)))
  have r : (dataMap (radiusInput s) [Block s m,R0,R0,Vec 3]).eval (sampled s m w ε t y) = .cons (scalar (radius s b)) .nil :=
    (dataMap_eval (radiusInput s) b tail).trans (radiusInput_eval s b)
  rw [ballSample, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  rw [r]
  change (Tuple.cons b (.cons (packedBlock s m w) (.cons (scalar ε) (.cons (scalar t) .nil)))).append
    (ballProjection.eval (.cons (scalar (radius s b)) (.cons (vectorTensor y) .nil))) = _
  rw [ballProjection_eq (radius s b) y hy]
  rfl

private theorem pointValue_eval (c : Tensor (CellIntegral.Coeff m)) (e cap t : Tensor R0) :
    (pointValue m).eval (.cons c (.cons e (.cons cap (.cons t .nil)))) =
      .cons (((CellIntegral.value m).eval (.cons c (.cons t .nil))).get .here) .nil := by
  rw [pointValue, TensorMap.pipeMaps_eval]
  change (CellIntegral.value m).eval (.cons c (.cons t .nil)) = _
  exact one _

attribute [local irreducible] CellIntegral.value polynomial decodedActuator decodedAdjoint

set_option maxHeartbeats 220000 in
private theorem pointArgs_eval (s : ReductionAdjoint.Layout n) (m : ℕ) (w : Tensor (Data s m))
    (i j : Fin (count s)) (ε t : ℝ) (y : Space)
    (agreeF : ActuatorAgreement s (baseData s m w) i) (agreeM : AdjointAgreement s (baseData s m w) j) :
    (pointArgs s m i j).eval (sampled s m w ε t y) =
      .cons (vectorTensor (decodedActuator s (baseData s m w) i t y))
        (.cons (vectorTensor (decodedAdjoint s (baseData s m w) j t y))
          (.cons (((CellIntegral.value m).eval (.cons (polynomial s m w i j) (.cons (scalar t) .nil))).get .here)
            (.cons (scalar (error s m w i j)) (.cons (scalar ε) .nil)))) := by
  rw [pointArgs]
  simp only [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, row_eval s m w i j ε t y,
    actuator_eval s m w i ε t y agreeF, adjoint_eval s m w j ε t y agreeM]
  erw [pointValue_eval]
  rfl

private theorem scalar_region_positive (r : TensorMap (P :: T) [R0]) (w : Tensor P) (xs : Tuple Tensor T)
    (pass : (⟨[[]],r⟩ : Region P T).Mem w xs) :
    0 < (r.eval (.cons w xs)).get .here scalarCoord :=
  (scalarPositive_iff _).1 pass scalarCoord

attribute [local irreducible] sample ballSample pointArgs costArgs error cap target radius Region.Mem

private theorem costMap_eval (s : ReductionAdjoint.Layout n) (m : ℕ)
    (w : Tensor (Data s m)) (i j : Fin (count s)) (ε : ℝ) :
    ((costMap s m i j).eval (.cons w (tests s ε 0 0))).get .here scalarCoord =
      OffsetEnclosure.pairingCost (polynomial s m w i j) (radius s (baseData s m w))
        (target s (baseData s m w) i j) (error s m w i j) (cap s m w i j) ε := by
  have ht : (0 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  rw [costMap, TensorMap.pipeMaps_eval, sample_eval s m w ε 0 ht 0, TensorMap.pipeMaps_eval,
    costArgs_eval s m w i j ε 0 0]
  rfl

private theorem pointMap_eval (s : ReductionAdjoint.Layout n) (m : ℕ)
    (w : Tensor (Data s m)) (i j : Fin (count s)) (ε t : ℝ) (y : Space)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Metric.closedBall (0 : Space) (radius s (baseData s m w)))
    (agreeF : ActuatorAgreement s (baseData s m w) i) (agreeM : AdjointAgreement s (baseData s m w) j) :
    ((pointMap s m i j).eval (.cons w (tests s ε t y))).get .here scalarCoord =
      OffsetEnclosure.pairingAt (polynomial s m w i j) t
        (vectorTensor (decodedActuator s (baseData s m w) i t y))
        (vectorTensor (decodedAdjoint s (baseData s m w) j t y)) (error s m w i j) ε := by
  rw [pointMap, TensorMap.pipeMaps_eval, sample_eval s m w ε t ht y, TensorMap.pipeMaps_eval,
    ballSample_eval s m w ε t y hy, TensorMap.pipeMaps_eval, pointArgs_eval s m w i j ε t y agreeF agreeM]
  rfl

theorem cost_of_witness (s : ReductionAdjoint.Layout n) (m : ℕ)
    (base : Certificate (ReductionAdjoint.Data s) (Tests s))
    (w : (extend s m base).witness) (i j : Fin (count s)) (hj : (rows s).rowShift.shift.adjoint j)
    (admitted : AdmitsSamples s base (baseData s m w.val)) (ε : ℝ) (he : 0 < ε) :
    0 < OffsetEnclosure.pairingCost (polynomial s m w.val i j) (radius s (baseData s m w.val))
      (target s (baseData s m w.val) i j) (error s m w.val i j) (cap s m w.val i j) ε := by
  have ht : (0 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have pass := (pairing_tests_of_witness s m base w i j hj admitted ε 0 0 he ht).2
  exact costMap_eval s m w.val i j ε ▸ scalar_region_positive (costMap s m i j) w.val (tests s ε 0 0) pass

/-- The exact integral is enclosed by the actuator–adjoint cap read from
the packed witness. Joint measurability follows from the two packed field
evaluators and their agreement with the decoded profile fields. -/
def pairingChecks_of_witness (s : ReductionAdjoint.Layout n) (m : ℕ)
    (base : Certificate (ReductionAdjoint.Data s) (Tests s))
    (w : (extend s m base).witness) (i j : Fin (count s)) (hj : (rows s).rowShift.shift.adjoint j)
    (admitted : AdmitsSamples s base (baseData s m w.val))
    (agreeF : ActuatorAgreement s (baseData s m w.val) i)
    (agreeM : AdjointAgreement s (baseData s m w.val) j) :
    OffsetEnclosure.PairingChecks m (radius s (baseData s m w.val))
      (target s (baseData s m w.val) i j) (cap s m w.val i j)
      (decodedActuator s (baseData s m w.val) i) (decodedAdjoint s (baseData s m w.val) j) := by
  let b := baseData s m w.val
  let F := decodedActuator s b i
  let M := decodedAdjoint s b j
  have measF := decodedActuator_measurable s b i agreeF
  have measM := decodedAdjoint_measurable s b j agreeM
  have meas : Measurable (fun z : ℝ × Space => inner ℝ (F z.1 z.2) (M z.1 z.2)) := measF.inner measM
  refine OffsetEnclosure.PairingChecks.of_measurable (n := m) (r := radius s b)
    (target := target s b i j) (bound := cap s m w.val i j) (F := F) (M := M)
    (polynomial s m w.val i j) (error s m w.val i j) meas ?_ (cost_of_witness s m base w i j hj admitted)
  intro t ht y hy ε he
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have pass := (pairing_tests_of_witness s m base w i j hj admitted ε t y he ht').1
  exact pointMap_eval s m w.val i j ε t y ht' hy agreeF agreeM ▸
    scalar_region_positive (pointMap s m i j) w.val (tests s ε t y) pass

set_option maxHeartbeats 250000 in
/-- Recover the exact paper pairing on the actuator and adjoint fields
installed by the checked reduction decoder. -/
def pairingChecks_of_reduction (s : ReductionAdjoint.Layout n) (m : ℕ)
    (w : (extend s m (ReductionAdjoint.certificate s)).witness)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (ReductionAdjoint.parameters s) C nE nM)
    (validCount : D.mesh.count = n) (B : ReductionEntries (ReductionAdjoint.parameters s))
    (i j : Fin (count s))
    (hj : j ∈ (ReductionAdjoint.decodedData s (baseData s m w.val) reps D validCount B).cert.adjointSet) :
    let p := baseData s m w.val
    let d := (ReductionAdjoint.decodedData s p reps D validCount B).cert
    let Z := (ReductionAdjoint.reduction s p B).adjointFields
    OffsetEnclosure.PairingChecks m (radius s p) (d.frame i j) (cap s m w.val i j)
      (d.actuator i) (shapeInfoField Z.params (Z.field j)) := by
  let p := baseData s m w.val
  let base := baseWitness s m (ReductionAdjoint.certificate s) w
  have selected := decodedActive s p reps D validCount B j hj
  have agrees := agreements_of_reduction s base agree
  have checks := pairingChecks_of_witness s m (ReductionAdjoint.certificate s) w i j selected
    (admits_reduction s p) (agrees.1 i) (agrees.2 j selected)
  dsimp only
  erw [← decodedFrame_eq s p reps D validCount B i j,
    ← decodedActuator_eq s p reps D validCount B i, ← decodedAdjoint_eq s p B j]
  exact checks

set_option maxHeartbeats 250000 in
/-- Use the checked pairing cap vector in the scalar inclusion test. -/
def actuatorPairingChecks_of_reduction (s : ReductionAdjoint.Layout n) (m : ℕ)
    (w : (extend s m (ReductionAdjoint.certificate s)).witness)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (ReductionAdjoint.parameters s) C nE nM)
    (validCount : D.mesh.count = n) (B : ReductionEntries (ReductionAdjoint.parameters s))
    (inclusion : let d := (ReductionAdjoint.decodedData s (baseData s m w.val) reps D validCount B).cert
      ∀ j ∈ d.adjointSet, ∀ ε : ℝ, 0 < ε → allPositive [[]]
        ((CertificateScalars.adjointInclusion (count s)).eval
          (CertificateScalars.adjointInclusionArgsFor d j (fun i => cap s m w.val i j) ε))) :
    let p := baseData s m w.val
    ActuatorPairing.Checks m (radius s p) (ReductionAdjoint.decodedData s p reps D validCount B).cert
      (ReductionAdjoint.reduction s p B).adjointFields :=
  ⟨cap s m w.val, fun j hj i => pairingChecks_of_reduction s m w agree reps D validCount B i j hj, inclusion⟩

end
end AlpogeBuckmaster.Translation.ReductionActuatorPairing
