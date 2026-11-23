import Certificate.ProfileTime
import Certificate.ShiftEnclosure

namespace AlpogeBuckmaster.Translation.ProfileTime
open NumericalCertificates RealNode

def referenceTime (s : ShiftEnclosure.Layout) :
    TensorMap [ShiftEnclosure.Data s, Vec s.chart.parameters, R0, Vec 3] [Vec 3] :=
  (ShiftEnclosure.referenceArgs s).pipeMaps (evaluate (ShiftEnclosure.refC s) s.refMembers)

def familyTime (s : ShiftEnclosure.Layout) :
    TensorMap [ShiftEnclosure.Data s, Vec s.chart.parameters, R0, Vec 3] [Vec 3] :=
  let prepare : TensorMap [ShiftEnclosure.Data s, Vec s.chart.parameters, R0, Vec 3]
      [ProfileField.FamilyData s.chart s.centre s.tangents, Vec s.chart.parameters, R0, Vec 3] :=
    tensorMap [w,q,σ,y] =>
      letTensor block : ProfileField.FamilyData s.chart s.centre s.tangents :=
        ShiftEnclosure.slice w scalarWidth;
      yieldTensors [block,q,σ,y]
  prepare.pipeMaps (affine s.chart s.centre s.tangents s.arity)

end AlpogeBuckmaster.Translation.ProfileTime
