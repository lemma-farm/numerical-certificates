import Certificate.ReductionScalars
import Translation.CertificateScalarsPacked
import Translation.ReductionAdjoint

namespace AlpogeBuckmaster.Translation.ReductionScalars

open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation Breakdown.CellLayerSystem CertReduction MeasureTheory
open ReductionAdjoint (Layout parameters Data)
open scoped ENNReal
open private one baseArgs_eval pull_mem from Translation.AppendBlock
open private adjointInput_eval from Translation.ReductionAdjoint
noncomputable section

def baseData (s : Layout n) (w : Tensor (ReductionScalars.Data s)) : Tensor (ReductionAdjoint.Data s) :=
  AppendBlock.baseData (ActuatorEnergyCandidate.arity (shape s)) (AppendBlock.baseData 8 w)

def baseWitness (s : Layout n) (w : (certificate s).witness) : (ReductionAdjoint.certificate s).witness :=
  CertificateScalarsAssembly.baseWitness (shape s) (shapeInput s) (ReductionAdjoint.certificate s) w

def shapeData (s : Layout n) (w : Tensor (ReductionScalars.Data s)) : Tensor (ShapeCandidate.Data (shape s)) :=
  CertificateScalarsAssembly.shapeData (shape s) (shapeInput s) w

def baseShape (s : Layout n) (w : Tensor (ReductionAdjoint.Data s)) : Tensor (ShapeCandidate.Data (shape s)) :=
  AdjointCandidate.baseData s.base.base.base
    (InstantiationCandidate.baseData s.base.base (ReductionCandidate.core s.base.base (ReductionAdjoint.reductionData s w)))

/-- The shape view is the actual nested reduction prefix, including its shift data. -/
theorem shapeInput_eval (s : Layout n) (w : Tensor (ReductionAdjoint.Data s)) :
    (shapeInput s).eval (.cons w .nil) = .cons (baseShape s w) .nil := by
  rw [shapeInput, TensorMap.pipeMaps_eval,
    one ((AppendBlock.prefixMap (ReductionAdjoint.width s) (AdjointEnclosure.blockWidth (ReductionAdjoint.enclosure s))).eval _)]
  rw [TensorMap.pipeMaps_eval]
  change (AdjointCandidate.baseInput s.base.base.base).eval
    ((ReductionAdjoint.adjointInput s.base).eval (.cons (ReductionAdjoint.baseData s w) .nil)) = _
  rw [adjointInput_eval]
  exact one _

theorem shapeData_eq (s : Layout n) (w : Tensor (ReductionScalars.Data s)) :
    shapeData s w = baseShape s (baseData s w) := by
  change ((shapeInput s).eval (.cons (baseData s w) .nil)).get .here = _
  rw [shapeInput_eval]
  rfl

attribute [local irreducible] Region.Mem

theorem positive_premise (s : Layout n) (w : Tensor (ReductionAdjoint.Data s))
    (x : Tuple Tensor (Tests s)) (h : ∀ o : Coord [], 0 < x.get .here o) :
    (ReductionAdjoint.certificate s).premise.Mem w x :=
  (pull_mem _ _ _ _ _ _ (baseArgs_eval (a := ReductionAdjoint.width s)
    (b := AdjointEnclosure.blockWidth (ReductionAdjoint.enclosure s)) w x)).mpr
    (ReductionAdjoint.positive_premise s w x h)

def cellWitness (s : Layout n) (w : (ReductionAdjoint.certificate s).witness) :
    (CellConstants.certificate (shape s)).witness :=
  let a := ReductionAdjoint.enclosureWitness s w
  AdjointCandidate.constantsWitness s.base.base.base
    (AdjointEnclosure.baseWitness (ReductionAdjoint.enclosure s) a)

theorem cellWitness_value (s : Layout n) (w : (ReductionAdjoint.certificate s).witness) :
    (cellWitness s w).val = baseShape s w.val := by
  change AdjointCandidate.baseData s.base.base.base
    (AdjointEnclosure.baseData (ReductionAdjoint.enclosure s) (ReductionAdjoint.enclosureData s w.val)) = _
  rw [ReductionAdjoint.enclosure_base]
  rfl

def scalarWitness (s : Layout n) (w : (certificate s).witness) :
    (CertificateScalars.certificate (shape s)).witness :=
  CertificateScalarsAssembly.scalarWitness (shape s) (shapeInput s) (ReductionAdjoint.certificate s) w
    (cellWitness s (baseWitness s w))
    ((cellWitness_value s (baseWitness s w)).trans (shapeData_eq s w.val).symm)
    (positive_premise s (baseWitness s w).val)

def coreData (s : Layout n) (w : Tensor (ReductionScalars.Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n) (B : ReductionEntries (parameters s)) :=
  ReductionAdjoint.decodedData s (baseData s w) reps
    (CertificateScalars.ambientData (shape s) (shapeData s w) D) count B

/-- The added scalar data retain the actual extended defect and adjoint fields. -/
def decodedData (s : Layout n) (w : Tensor (ReductionScalars.Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n) (B : ReductionEntries (parameters s)) :=
  CertificateScalars.installData (shape s) (shapeData s w) (coreData s w reps D count B)

theorem checks_of_witness
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n)
    (X : Instance.InstanceData (parameters s) C nE nM) (N : CoerciveNumbers) (B : ReductionEntries (parameters s)) :
    ReductionAdjoint.Checks (coreData s w.val reps D count B)
      (ReductionAdjoint.instanceData s (baseData s w.val) X)
      (ReductionAdjoint.numbers s (baseData s w.val) N)
      (ReductionAdjoint.reduction s (baseData s w.val) B) :=
  ReductionAdjoint.checks_of_witness regularity agree s (baseWitness s w) reps
    (CertificateScalars.ambientData (shape s) (shapeData s w.val) D) count X N B

end
end AlpogeBuckmaster.Translation.ReductionScalars
