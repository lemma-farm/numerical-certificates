import Certificate.CellConstants
import Certificate.InstanceDataModes

namespace AlpogeBuckmaster.Translation.InstanceData
open NumericalCertificates
open RowActuators (Layout)
open ShapeCandidate (Data Tests)

def modeArgs (s : Layout n) : TensorMap (Data s :: Tests s) [Data s,R0] :=
  tensorMap [w,ε,_r,_z,_v,_q,_σ,_y,_h] => yieldTensors [w,ε]

/-- Check the actuator mode restrictions alongside the shared cell witness. -/
def certificate (s : Layout n) (m : ModeLayout s.rowShift.shift.chart.parameters nE nM) :
    Certificate (Data s) (Tests s) where
  premise := (CellConstants.certificate s).premise
  conclusion :=
    let modes := (modeCertificate (Data s) m).conclusion
    Region.inter (CellConstants.certificate s).conclusion
      ⟨modes.shapes, (modeArgs s).pipeMaps modes.residuals⟩

end AlpogeBuckmaster.Translation.InstanceData
