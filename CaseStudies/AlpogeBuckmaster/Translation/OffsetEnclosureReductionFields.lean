import Translation.OffsetEnclosureReduction
import Certificate.OffsetEnclosureDefect

namespace AlpogeBuckmaster.Translation.ReductionOffset
open NumericalCertificates RealNode
open private pull from Certificate.AppendBlock
open private baseArgs_eval pull_mem from Translation.AppendBlock
open private extensionArgs_eval from Translation.OffsetEnclosureView
open private reduction_positive from Translation.OffsetEnclosureReduction
noncomputable section

abbrev CoefficientFields (s : ReductionAdjoint.Layout n) :=
  OffsetEnclosure.Coefficient (count s) → TensorMap (OffsetEnclosure.FieldInputs s.base.base) [Vec 3]

abbrev DefectField (s : ReductionAdjoint.Layout n) := TensorMap (OffsetEnclosure.FieldInputs s.base.base) [Vec 3]

private def fieldChecks (s : ReductionAdjoint.Layout n) (m : ℕ) (coeff : CoefficientFields s)
    (defect : DefectField s) : Region (OffsetEnclosure.Data s.base.base m) (ReductionAdjoint.Tests s) :=
  ((OffsetEnclosure.pairChecks s.base.base m coeff).foldr Region.inter ⟨[],.ret .nil⟩).inter
    (OffsetEnclosure.defectCheck s.base.base m defect)

/-- Ball pairing and exterior defect tests share the cumulative reduction
data, packed charges and universally tested spatial and parameter inputs. -/
def withFields (s : ReductionAdjoint.Layout n) (m : ℕ) (coeff : CoefficientFields s) (defect : DefectField s) :
    Certificate (Data s m) (ReductionAdjoint.Tests s) :=
  let base := certificate s m
  let args := OffsetEnclosure.extensionArgs s.base.base m (reductionView s)
  ⟨base.premise, base.conclusion.inter (pull args (fieldChecks s m coeff defect))⟩

attribute [local irreducible] Region.Mem

private def eraseCheck (c : Certificate P T) (r : Region P T)
    (w : (⟨c.premise, c.conclusion.inter r⟩ : Certificate P T).witness) : c.witness :=
  ⟨w.val, fun xs hp => ((Region.inter_mem _ _ _ _).1 (w.property xs hp)).1⟩

private theorem eraseCheck_val (c : Certificate P T) (r : Region P T)
    (w : (⟨c.premise, c.conclusion.inter r⟩ : Certificate P T).witness) :
    (eraseCheck c r w).val = w.val := rfl

def withoutFields (s : ReductionAdjoint.Layout n) (m : ℕ) (coeff : CoefficientFields s) (defect : DefectField s)
    (w : (withFields s m coeff defect).witness) : (certificate s m).witness :=
  eraseCheck (certificate s m) (pull (OffsetEnclosure.extensionArgs s.base.base m (reductionView s))
    (fieldChecks s m coeff defect)) w

attribute [local irreducible] offsetWitness withoutFields

set_option maxHeartbeats 700000 in
private theorem withoutFields_data (s : ReductionAdjoint.Layout n) (m : ℕ) (coeff : CoefficientFields s)
    (defect : DefectField s) (w : (withFields s m coeff defect).witness) :
    (offsetWitness s m (withoutFields s m coeff defect w)).val =
      OffsetEnclosure.extensionData s.base.base m (reductionView s) w.val := by
  rw [offsetWitness_data, withoutFields]
  let base := certificate s m
  let check := pull (OffsetEnclosure.extensionArgs s.base.base m (reductionView s)) (fieldChecks s m coeff defect)
  let v : (⟨base.premise, base.conclusion.inter check⟩ : Certificate (Data s m) (ReductionAdjoint.Tests s)).witness := w
  change OffsetEnclosure.extensionData s.base.base m (reductionView s) (eraseCheck base check v).val =
    OffsetEnclosure.extensionData s.base.base m (reductionView s) v.val
  exact congrArg (OffsetEnclosure.extensionData s.base.base m (reductionView s)) (eraseCheck_val base check v)

set_option maxHeartbeats 600000 in
private theorem fields_pass (s : ReductionAdjoint.Layout n) (m : ℕ) (coeff : CoefficientFields s)
    (defect : DefectField s) (w : (withFields s m coeff defect).witness)
    (xs : Tuple Tensor (ReductionAdjoint.Tests s))
    (hp : (OffsetEnclosure.candidate s.base.base m).premise.Mem
      (offsetWitness s m (withoutFields s m coeff defect w)).val xs) :
    (fieldChecks s m coeff defect).Mem
      (offsetWitness s m (withoutFields s m coeff defect w)).val xs := by
  let b := s.base.base
  let data := OffsetEnclosure.extensionData b m (reductionView s) w.val
  rw [withoutFields_data] at hp ⊢
  change (OffsetEnclosure.candidate b m).premise.Mem data xs at hp
  have args := baseArgs_eval (a := OffsetEnclosure.baseWidth b) (b := OffsetEnclosure.blockWidth (count s) m) data xs
  have pre : (ReductionCandidate.certificate b).premise.Mem (OffsetEnclosure.baseData b m data) xs :=
    (pull_mem _ _ _ _ _ _ args).1 hp
  have pos := reduction_positive b (OffsetEnclosure.baseData b m data) xs pre
  have valid := ReductionAdjoint.positive_premise s (baseData s m w.val) xs pos
  have admitted : (ReductionAdjoint.certificate s).premise.Mem (baseData s m w.val) xs :=
    (pull_mem _ _ _ _ _ _ (baseArgs_eval (a := ReductionAdjoint.width s)
      (b := AdjointEnclosure.blockWidth (ReductionAdjoint.enclosure s)) (baseData s m w.val) xs)).2 valid
  have outer : (withFields s m coeff defect).premise.Mem w.val xs :=
    (pull_mem _ _ _ _ _ _ (baseArgs_eval (a := width s) (b := OffsetEnclosure.blockWidth (count s) m) w.val xs)).2 admitted
  have pass := ((Region.inter_mem _ _ _ _).1 (w.property xs outer)).2
  exact (pull_mem _ _ _ _ _ _ (extensionArgs_eval b m (reductionView s) w.val xs)).1 pass

def pairWitness (s : ReductionAdjoint.Layout n) (m : ℕ) (coeff : CoefficientFields s) (defect : DefectField s)
    (w : (withFields s m coeff defect).witness) : (OffsetEnclosure.withPairs s.base.base m coeff).witness := by
  let o := offsetWitness s m (withoutFields s m coeff defect w)
  refine ⟨o.val, fun xs hp => (Region.inter_mem _ _ _ _).2 ⟨o.property xs hp, ?_⟩⟩
  exact ((Region.inter_mem _ _ _ _).1 (fields_pass s m coeff defect w xs hp)).1

def defectWitness (s : ReductionAdjoint.Layout n) (m : ℕ) (coeff : CoefficientFields s) (defect : DefectField s)
    (w : (withFields s m coeff defect).witness) : (OffsetEnclosure.withDefectTail s.base.base m defect).witness := by
  let o := offsetWitness s m (withoutFields s m coeff defect w)
  refine ⟨o.val, fun xs hp => (Region.inter_mem _ _ _ _).2 ⟨o.property xs hp, ?_⟩⟩
  exact ((Region.inter_mem _ _ _ _).1 (fields_pass s m coeff defect w xs hp)).2

set_option maxHeartbeats 650000 in
theorem pairWitness_data (s : ReductionAdjoint.Layout n) (m : ℕ) (coeff : CoefficientFields s) (defect : DefectField s)
    (w : (withFields s m coeff defect).witness) :
    (pairWitness s m coeff defect w).val = OffsetEnclosure.extensionData s.base.base m (reductionView s) w.val := by
  unfold pairWitness
  exact withoutFields_data s m coeff defect w

set_option maxHeartbeats 650000 in
theorem defectWitness_data (s : ReductionAdjoint.Layout n) (m : ℕ) (coeff : CoefficientFields s) (defect : DefectField s)
    (w : (withFields s m coeff defect).witness) :
    (defectWitness s m coeff defect w).val = OffsetEnclosure.extensionData s.base.base m (reductionView s) w.val := by
  unfold defectWitness
  exact withoutFields_data s m coeff defect w

end
end AlpogeBuckmaster.Translation.ReductionOffset
