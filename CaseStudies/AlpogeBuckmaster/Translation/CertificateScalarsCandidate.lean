import Certificate.CertificateScalarsCandidate
import Translation.AppendBlock
import Translation.CertificateScalars
import Translation.ActuatorPairing
import Translation.DefectRows

namespace AlpogeBuckmaster.Translation.CertificateScalarsCandidate

open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation Breakdown.CellLayerSystem
open RowActuators (Layout)
open ShapeCandidate (Data Tests)
open private dataMap pull from Certificate.AppendBlock
open private liftRefs inputRefs from NumericalCertificates.DSL
open private select_lift select_all one pull_mem from Translation.AppendBlock
noncomputable section

def shapeData (s : Layout n) (view : TensorMap [P] [Data s]) (w : Tensor P) : Tensor (Data s) :=
  (view.eval (.cons w .nil)).get .here

private theorem shapeArgs_eval (s : Layout n) (view : TensorMap [P] [Data s])
    (w : Tensor P) (x : Tuple Tensor (Tests s)) :
    (shapeArgs s view).eval (.cons w x) = .cons (shapeData s view w) x := by
  simp only [shapeArgs, dataMap, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change (view.eval (.cons w .nil)).append (selectTensors (.cons w x) (liftRefs _ (inputRefs _))) = _
  rw [select_lift, select_all, one (view.eval _)]
  rfl

def baseWitness (s : Layout n) (view : TensorMap [P] [Data s]) (base : Certificate P (Tests s))
    (w : (extend s view base).witness) : base.witness :=
  ⟨w.val, fun x hp => ((Region.inter_mem _ _ _ _).mp (w.property x hp)).1⟩

attribute [local irreducible] Region.Mem

/-- The prefix's cell witness and the added checks verify the same shape table. -/
def scalarWitness (s : Layout n) (view : TensorMap [P] [Data s]) (base : Certificate P (Tests s))
    (w : (extend s view base).witness) (cell : (CellConstants.certificate s).witness)
    (same : cell.val = shapeData s view w.val)
    (admit : ∀ x, (CellConstants.certificate s).premise.Mem cell.val x → base.premise.Mem w.val x) :
    (CertificateScalars.certificate s).witness := by
  refine ⟨cell.val, ?_⟩
  intro x hp
  let extra := (CertificateScalars.twistCheck s).inter (CertificateScalars.periodCheck s)
  have p : (pull (shapeArgs s view) extra).Mem w.val x :=
    ((Region.inter_mem _ _ _ _).mp (w.property x (admit x hp))).2
  have eval : (shapeArgs s view).eval (.cons w.val x) = .cons cell.val x :=
    (shapeArgs_eval s view w.val x).trans (congrArg (fun u => Tuple.cons u x) same.symm)
  have more : extra.Mem cell.val x := (pull_mem (shapeArgs s view) extra w.val x cell.val x eval).mp p
  exact (Region.inter_mem (CellConstants.certificate s).conclusion extra cell.val x).mpr
    ⟨cell.property x hp, more⟩

end
end AlpogeBuckmaster.Translation.CertificateScalarsCandidate
