import Certificate.WeightCartesianJet
import Certificate.WeightPartialJet

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode Splines

private def tablePartials (d : ℕ) (i : Fin nt) (j : Fin nx) :
    TensorMap [Coeffs nt nx dt dx,R0,R0,Vec 3,R0] [R0,R0,R0,R0,R0,R0] :=
  let select : TensorMap [Coeffs nt nx dt dx,R0,R0,Vec 3,R0] [Coeffs nt nx dt dx,R0,R0] :=
    tensorMap [c,t,x,_y,_L] => yieldTensors [c,t,x]
  select.pipeMaps (weightPartialJet d i j)

/-- Evaluate one specified table branch and its Cartesian derivatives. -/
def weightTableCartesianJet (d : ℕ) (upper : Bool) (i : Fin nt) (j : Fin nx) :
    TensorMap [Coeffs nt nx dt dx,R0,R0,Vec 3,R0] [R0,Vec 3,Mat 3 3] :=
  let point : TensorMap [Coeffs nt nx dt dx,R0,R0,Vec 3,R0] [Vec 3,R0] :=
    tensorMap [_c,_t,_x,y,L] => yieldTensors [y,L]
  ((tablePartials d i j).pairMaps point).pipeMaps (weightCartesianJet upper)

end AlpogeBuckmaster.Translation.WeightEnclosure
