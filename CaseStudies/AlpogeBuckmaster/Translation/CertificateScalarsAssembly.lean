import Certificate.CertificateScalarsAssembly
import Translation.ActuatorEnergyCandidate
import Translation.CertificateScalarsSecants

namespace AlpogeBuckmaster.Translation.CertificateScalarsAssembly

open NumericalCertificates ComplexNode Breakdown Breakdown.CertCell.GivenShape
open RowActuators (Layout)
open ShapeCandidate (Tests)
open private one baseArgs_eval pull_mem from Translation.AppendBlock
noncomputable section

def energyWitness (s : Layout n) (view : TensorMap [CVec a] [ShapeCandidate.Data s])
    (base : Certificate (CVec a) (Tests s)) (w : (certificate s view base).witness) :
    (energyCertificate s view base).witness :=
  CertificateScalarsSecants.baseWitness s (ActuatorEnergyCandidate.shapeInput s view) _ w

def prefixWitness (s : Layout n) (view : TensorMap [CVec a] [ShapeCandidate.Data s])
    (base : Certificate (CVec a) (Tests s)) (w : (certificate s view base).witness) :
    (CertificateScalarsCandidate.extend s view base).witness :=
  ActuatorEnergyCandidate.baseWitness s view _ (energyWitness s view base w)

def baseWitness (s : Layout n) (view : TensorMap [CVec a] [ShapeCandidate.Data s])
    (base : Certificate (CVec a) (Tests s)) (w : (certificate s view base).witness) :
    base.witness :=
  CertificateScalarsCandidate.baseWitness s view base (prefixWitness s view base w)

def shapeData (s : Layout n) (view : TensorMap [CVec a] [ShapeCandidate.Data s]) (w : Tensor (Data s a)) :
    Tensor (ShapeCandidate.Data s) :=
  ActuatorEnergyCandidate.shapeData s view (CertificateScalarsSecants.baseData w)

theorem base_shape (s : Layout n) (view : TensorMap [CVec a] [ShapeCandidate.Data s])
    (base : Certificate (CVec a) (Tests s)) (w : (certificate s view base).witness) :
    CertificateScalarsCandidate.shapeData s view (baseWitness s view base w).val = shapeData s view w.val :=
  rfl

/-- For the existing packed certificates the premise is just positive slack.
The implication suffices, so the original certificate remains accessible. -/
def Admits (s : Layout n) (base : Certificate (CVec a) (Tests s)) (w : Tensor (CVec a)) : Prop :=
  ∀ x : Tuple Tensor (Tests s), (∀ o : Coord [], 0 < x.get .here o) → base.premise.Mem w x

def scalarWitness (s : Layout n) (view : TensorMap [CVec a] [ShapeCandidate.Data s])
    (base : Certificate (CVec a) (Tests s)) (w : (certificate s view base).witness)
    (cell : (CellConstants.certificate s).witness) (same : cell.val = shapeData s view w.val)
    (admit : Admits s base (baseWitness s view base w).val) :
    (CertificateScalars.certificate s).witness := by
  refine CertificateScalarsCandidate.scalarWitness s view base (prefixWitness s view base w)
    cell same ?_
  intro x hp
  apply admit x
  cases x with | cons ε xs =>
  unfold Region.Mem at hp
  exact hp.1

theorem secants (s : Layout n) (view : TensorMap [CVec a] [ShapeCandidate.Data s])
    (base : Certificate (CVec a) (Tests s)) (w : (certificate s view base).witness)
    (admit : Admits s base (baseWitness s view base w).val) :
    Nontriviality.Passes s.rowShift.shift (CertificateScalarsSecants.bounds w.val)
      (CertificateScalars.shiftTable s (shapeData s view w.val)) := by
  have view_eq : CertificateScalarsSecants.shapeData s (ActuatorEnergyCandidate.shapeInput s view) w.val =
      shapeData s view w.val := by
    unfold CertificateScalarsSecants.shapeData CertificateScalarsCandidate.shapeData shapeData
      ActuatorEnergyCandidate.shapeData ActuatorEnergyCandidate.shapeInput
    rw [TensorMap.pipeMaps_eval, one ((AppendBlock.prefixMap a _).eval _)]
    rfl
  rw [← view_eq]
  apply CertificateScalarsSecants.passes s (ActuatorEnergyCandidate.shapeInput s view) _ w
  intro x hx
  have hp := admit x hx
  exact (pull_mem _ _ _ _ _ _ (baseArgs_eval (CertificateScalarsSecants.baseData w.val) x)).mpr hp

/-- Recover the actuator samples and radius/size budget from the same
certificate that supplies the scalar and secant tests. -/
def energyChecks (s : Layout n) (view : TensorMap [CVec a] [ShapeCandidate.Data s])
    (base : Certificate (CVec a) (Tests s)) (w : (certificate s view base).witness)
    (F : GivenShapeEntry (ActuatorEnergyCandidate.arity s))
    {act : Fin (ActuatorEnergyCandidate.arity s) → ℝ → Space → Space}
    (actual : ∀ i,
      let entry := ActuatorSupport.shapeEntry (RowActuators.supportLayout s)
        (ShapeCandidate.baseData s (shapeData s view w.val)) F
      act i = shapeInfoField (entry.actuatorParams i) (entry.actuators i))
    (agree : ∀ i, ProfileField.AgreesWithPaper ((RowActuators.supportLayout s).chart i)
      (((RowActuators.supportLayout s).members i).map ProfileField.CompactMember.rep)
      ((((RowActuators.supportLayout s).field i).eval
        (.cons (ShapeCandidate.baseData s (shapeData s view w.val)) .nil)).get .here))
    (admit : Admits s base (baseWitness s view base w).val) :
    ActuatorEnergy.Checks (ActuatorSupport.supportRadius (RowActuators.supportLayout s)
        (ShapeCandidate.baseData s (shapeData s view w.val)))
      (CertificateScalars.value s (shapeData s view w.val) .actuatorBound) act := by
  refine ActuatorEnergyCandidate.checks_of_witness s view _ (energyWitness s view base w) F actual agree ?_
  intro ε hε t _ y
  exact admit _ (fun _ => hε)

end
end AlpogeBuckmaster.Translation.CertificateScalarsAssembly
