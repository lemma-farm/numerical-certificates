import Certificate.ActuatorEnergyCandidate
import Certificate.CertificateScalarsSecants

namespace AlpogeBuckmaster.Translation.CertificateScalarsAssembly

open NumericalCertificates ComplexNode
open RowActuators (Layout)
open ShapeCandidate (Tests)

abbrev WithEnergy (s : Layout n) (a : ℕ) := ActuatorEnergyCandidate.Data s a
abbrev Data (s : Layout n) (a : ℕ) := CertificateScalarsSecants.Data (a + ActuatorEnergyCandidate.arity s)

def energyCertificate (s : Layout n) (view : TensorMap [CVec a] [ShapeCandidate.Data s])
    (base : Certificate (CVec a) (Tests s)) : Certificate (WithEnergy s a) (Tests s) :=
  ActuatorEnergyCandidate.extend s view (CertificateScalarsCandidate.extend s view base)

/-- Recheck scalar, actuator and secant conditions on one projected shape
table. Only the energy caps and secant bounds add columns to the prefix. -/
def certificate (s : Layout n) (view : TensorMap [CVec a] [ShapeCandidate.Data s])
    (base : Certificate (CVec a) (Tests s)) : Certificate (Data s a) (Tests s) :=
  CertificateScalarsSecants.extend s (ActuatorEnergyCandidate.shapeInput s view)
    (energyCertificate s view base)

end AlpogeBuckmaster.Translation.CertificateScalarsAssembly
