import Certificate.CertificateScalars
import Certificate.AppendBlock

namespace AlpogeBuckmaster.Translation.CertificateScalarsCandidate

open NumericalCertificates
open RowActuators (Layout)
open ShapeCandidate (Data Tests)
open private dataMap pull from Certificate.AppendBlock
open private liftRefs inputRefs from NumericalCertificates.DSL

def shapeArgs (s : Layout n) (view : TensorMap [P] [Data s]) :
    TensorMap (P :: Tests s) (Data s :: Tests s) :=
  (dataMap view (Tests s)).pairMaps (.ret (liftRefs _ (inputRefs (Tests s))))

/-- Add the twist and period tests to a checked candidate with a shape view.
The underlying certificate retains its tests and its existing cell checks. -/
def extend (s : Layout n) (view : TensorMap [P] [Data s]) (base : Certificate P (Tests s)) :
    Certificate P (Tests s) :=
  ⟨base.premise, base.conclusion.inter
    (pull (shapeArgs s view) ((CertificateScalars.twistCheck s).inter (CertificateScalars.periodCheck s)))⟩

end AlpogeBuckmaster.Translation.CertificateScalarsCandidate
