import Certificate.InstanceDataModel

namespace AlpogeBuckmaster.Translation.CellBoxReplay

open NumericalCertificates RealNode

/-- Project the five box-link errors from the existing nine-entry model table. -/
def errorValues (s : InstanceModel.Layout n) (K : Fin n) :
    TensorMap [InstanceModel.Data s] [Vec 5] :=
  let base := 1 + 9 * K.val
  tensorMap [w] =>
    letTensor v : R0 := CellRows.endpoint w base;
    letTensor c : R0 := CellRows.endpoint w (base+1);
    letTensor d : R0 := CellRows.endpoint w (base+2);
    letTensor g : R0 := CellRows.endpoint w (base+3);
    letTensor t : R0 := CellRows.endpoint w (base+8);
    letTensor e : Vec 5 := ∑ᵀ (i) over [v,c,d,g,t] =>
      δ[i,0]*v + δ[i,1]*c + δ[i,2]*d + δ[i,3]*g + δ[i,4]*t;
    yieldTensors [e]

end AlpogeBuckmaster.Translation.CellBoxReplay
