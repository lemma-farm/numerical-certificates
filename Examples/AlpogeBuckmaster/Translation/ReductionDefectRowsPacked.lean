import Certificate.ReductionDefectRowsPacked
import Translation.DefectRowsPacked
import Translation.ReductionDefectRowsInstalled

namespace AlpogeBuckmaster.Translation.ReductionDefectRowsPacked
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.CellReduction.Instantiation
open ReductionAdjoint (Layout)
open ReductionDefectEnergy (parameters)
open OffsetEnclosure (scalar)
open ShiftEnclosure (vectorTensor)
open private pull from Certificate.AppendBlock
open private pull_mem baseArgs_eval one from Translation.AppendBlock
open private clamp_eq from Auxiliary.ReductionActuatorPairing
open private prefix_premise decoded_params from Translation.ReductionDefectEnergy
noncomputable section

attribute [local irreducible] Region.Mem

abbrev parentData (s : Layout n) (degree : ℕ) (w : Tensor (Data s degree rows terms)) :=
  AppendBlock.baseData (DefectRowsPacked.width rows terms) w

abbrev blockData (s : Layout n) (degree : ℕ) (w : Tensor (Data s degree rows terms)) :=
  AppendBlock.blockData (parentWidth s degree) w

private theorem parentArgs_eval (s : Layout n) (degree rows terms : ℕ)
    (w : Tensor (Data s degree rows terms)) (x : Tensor (Vec rows)) (ts : Tuple Tensor (ReductionDefectPairing.Tests s)) :
    (parentArgs s degree rows terms).eval (.cons w (.cons x ts)) = .cons (parentData s degree w) ts := by
  cases ts with | cons a ts =>
  cases ts with | cons b ts =>
  cases ts with | cons c ts =>
  cases ts with | cons d ts =>
  cases ts with | cons e ts =>
  cases ts with | cons f ts =>
  cases ts with | cons g ts =>
  cases ts with | cons h ts =>
  cases ts
  rfl

def parentWitness (s : Layout n) (eval : ReductionDefectEnergy.Eval s) (degree terms : ℕ)
    (L : DefectRowsPacked.Layout (ReductionScalarBudgets.Data s) (parameters s) rows)
    (w : (certificate s eval degree terms L).witness) :
    (ReductionDefectPairing.certificate s eval degree).witness := by
  refine ⟨parentData s degree w.val, ?_⟩
  intro ts premise
  let x : Tensor (Vec rows) := fun _ => 0
  have h := w.property (.cons x ts) ((pull_mem _ _ _ _ _ _ (parentArgs_eval s degree rows terms w.val x ts)).mpr premise)
  exact (pull_mem _ _ _ _ _ _ (parentArgs_eval s degree rows terms w.val x ts)).mp ((Region.inter_mem _ _ _ _).mp h).1

private theorem parentPremise_of_pos (s : Layout n) (eval : ReductionDefectEnergy.Eval s) (degree : ℕ)
    (w : Tensor (ReductionDefectPairing.Data s degree)) (ts : Tuple Tensor (ReductionDefectPairing.Tests s))
    (positive : ∀ o : Coord [], 0 < ts.get .here o) : (ReductionDefectPairing.certificate s eval degree).premise.Mem w ts := by
  let b := ReductionActuatorPairing.blockWidth s degree
  let u := AppendBlock.baseData (a := ReductionDefectPairing.width s) b w
  have pass := prefix_premise s (ReductionDefectEnergy.baseData s u) ts positive
  have he := (pull_mem _ _ _ _ _ _ (baseArgs_eval (a := ReductionDefectEnergy.prefixWidth s)
    (b := ReductionDefectEnergy.m s + 2) u ts)).mpr pass
  exact (pull_mem _ _ _ _ _ _ (baseArgs_eval (a := ReductionDefectPairing.width s) (b := b) w ts)).mpr he

private def seedTest (s : Layout n) (z : Fin (parameters s) → ℝ) (t : ℝ) (y : Space) (ε : ℝ) :
    Tuple Tensor (ReductionDefectPairing.Tests s) :=
  .cons (scalar ε) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0)
    (.cons (fun o => z (o 0)) (.cons (scalar t) (.cons (vectorTensor y) (.cons (fun _ => 0) .nil)))))))

private def rawEnergy (s : Layout n) (degree : ℕ) (w : Tensor (Data s degree rows terms)) :
    Tensor (ReductionDefectEnergy.Data s) :=
  ((energyInput s degree).eval (.cons (parentData s degree w) .nil)).get .here

set_option maxHeartbeats 750000 in
private theorem rowArgs_eval (s : Layout n) (degree terms : ℕ)
    (w : Tensor (Data s degree rows terms)) (x : Fin rows → ℝ)
    (z : Fin (parameters s) → ℝ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : Space) (ε : ℝ) :
    let u := rawEnergy s degree w
    (rowArgs s degree rows terms).eval (.cons w (.cons (fun o => x (o 0)) (seedTest s z t y ε))) =
      .cons (ReductionDefectEnergy.baseData s u)
        (DefectRowsPacked.query (blockData s degree w) x (ReductionDefectEnergy.parameter s u z) t y ε) := by
  intro u
  unfold rowArgs
  simp only [TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  let buf := (parentInput s degree rows terms).eval (.cons w .nil)
  let sample := (energyInput s degree).eval buf
  have hb : buf = .cons (parentData s degree w) .nil := one _
  have hsample : sample = .cons u .nil := by
    change (energyInput s degree).eval buf = .cons u .nil
    rw [hb]
    exact one _
  let phase : Tensor R0 := fun _ => ∑ _ : Coord [],
    (Real.sqrt (t ^ 2) - Real.sqrt ((t - ((1 : ℤ) : ℝ)) ^ 2) + ((1 : ℤ) : ℝ)) / ((2 : ℤ) : ℝ)
  let εx : Tuple Tensor [R0, Vec rows] := .cons (scalar ε) (.cons (fun o => x (o 0)) .nil)
  let seed : Tuple Tensor [Vec (parameters s)] := .cons (fun o => z (o 0)) .nil
  let timeSpace : Tuple Tensor [R0, Vec 3] := .cons phase (.cons (vectorTensor y) .nil)
  change (((((ReductionDefectEnergy.baseInput s).eval sample).append
      ((AppendBlock.suffixMap (parentWidth s degree) (DefectRowsPacked.width rows terms)).eval (.cons w .nil))).append
      εx).append ((ShiftEnclosure.projectSeed (ReductionScalars.shape s).rowShift.shift).eval
        (((ReductionDefectEnergy.shiftInput s).eval sample).append seed))).append timeSpace = _
  rw [hsample, ReductionDefectEnergy.shift_eval]
  rw [one ((ReductionDefectEnergy.baseInput s).eval _), one ((AppendBlock.suffixMap _ _).eval _),
    one ((ShiftEnclosure.projectSeed _).eval _)]
  let atPhase (p : Tensor R0) : Tuple Tensor
      (DefectRowsPacked.Query (ReductionScalarBudgets.Data s) (parameters s) rows terms) :=
    .cons (ReductionDefectEnergy.baseData s u)
      (.cons (blockData s degree w) (.cons (scalar ε) (.cons (fun o => x (o 0))
        (.cons (fun o => ReductionDefectEnergy.parameter s u z (o 0)) (.cons p (.cons (vectorTensor y) .nil))))))
  exact congrArg atPhase (clamp_eq t ht)

/-- The point, inverse and budget queries all follow from the same extended witness. -/
theorem residuals (s : Layout n) (eval : ReductionDefectEnergy.Eval s) (degree terms : ℕ)
    (L : DefectRowsPacked.Layout (ReductionScalarBudgets.Data s) (parameters s) rows)
    (w : (certificate s eval degree terms L).witness) (x : Fin rows → ℝ)
    (z : Fin (parameters s) → ℝ) (t : ℝ) (y : Space) (ε : ℝ) (hε : 0 < ε) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let original := parentWitness s eval degree terms L w
    let u := (ReductionDefectPairing.baseWitness s eval degree original).val
    (DefectRowsPacked.checks L terms).Mem (ReductionDefectEnergy.baseData s u)
      (DefectRowsPacked.query (blockData s degree w.val) x (ReductionDefectEnergy.parameter s u z) t y ε) := by
  intro original u
  let ts := seedTest s z t y ε
  let xv : Tensor (Vec rows) := fun o => x (o 0)
  have premise := parentPremise_of_pos s eval degree (parentData s degree w.val) ts (fun _ => hε)
  have passed := w.property (.cons xv ts)
    ((pull_mem _ _ _ _ _ _ (parentArgs_eval s degree rows terms w.val xv ts)).mpr premise)
  exact (pull_mem _ _ _ _ _ _ (rowArgs_eval s degree terms w.val x z t ht y ε)).mp
    ((Region.inter_mem _ _ _ _).mp passed).2

end
end AlpogeBuckmaster.Translation.ReductionDefectRowsPacked
