import Translation.ReductionScalars

namespace AlpogeBuckmaster.Translation.ReductionScalars

open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CellReduction.Instantiation
open Breakdown.CellLayerSystem MeasureTheory
open ReductionAdjoint (Layout parameters)
open private pull from Certificate.AppendBlock
open private baseArgs_eval pull_mem from Translation.AppendBlock
noncomputable section

attribute [local irreducible] Region.Mem

theorem scalarWitness_value (s : Layout n) (w : (certificate s).witness) :
    (scalarWitness s w).val = shapeData s w.val :=
  (cellWitness_value s (baseWitness s w)).trans (shapeData_eq s w.val).symm

/-- Both packed suffixes preserve the original reduction premise. -/
theorem premise_of_pos (s : Layout n) (w : Tensor (ReductionScalars.Data s))
    (x : Tuple Tensor (Tests s)) (h : ∀ o : Coord [], 0 < x.get .here o) :
    (certificate s).premise.Mem w x := by
  let a := width s
  let k := ActuatorEnergyCandidate.arity (shape s)
  let P := (ReductionAdjoint.certificate s).premise
  let Q := pull (AppendBlock.baseArgs a k (Tests s)) P
  let v := CertificateScalarsSecants.baseData w
  have hp : P.Mem (AppendBlock.baseData k v) x := positive_premise s (baseData s w) x h
  have hq : Q.Mem v x :=
    (pull_mem (AppendBlock.baseArgs a k (Tests s)) P v x (AppendBlock.baseData k v) x
      (baseArgs_eval (a := a) (b := k) v x)).mpr hp
  change (pull (AppendBlock.baseArgs (a+k) 8 (Tests s)) Q).Mem w x
  exact (pull_mem (AppendBlock.baseArgs (a+k) 8 (Tests s)) Q w x v x
    (baseArgs_eval (a := a+k) (b := 8) w x)).mpr hq

theorem secants (s : Layout n) (w : (certificate s).witness) :
    Nontriviality.Passes (shape s).rowShift.shift (CertificateScalarsSecants.bounds w.val)
      (CertificateScalars.shiftTable (shape s) (shapeData s w.val)) :=
  CertificateScalarsAssembly.secants (shape s) (shapeInput s) (ReductionAdjoint.certificate s) w
    (positive_premise s (baseWitness s w).val)


end
end AlpogeBuckmaster.Translation.ReductionScalars
