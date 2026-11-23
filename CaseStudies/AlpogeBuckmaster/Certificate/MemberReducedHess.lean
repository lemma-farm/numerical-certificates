import Certificate.ProfileField
import Certificate.ReducedKeyJet
import Certificate.MovedSlopeJet
import Certificate.CartesianChartHess

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode ProfileKey
open private entry from Certificate.ProfileKey

private def reducedDirectional {n k : ℕ} (f : TensorMap [Vec n,Vec k,R0,Vec 3] [C3,C3,C3,C3,C3,C3]) :
    TensorMap [Vec n,Vec k,R0,Vec 3,Vec 3,Vec 3] [C3,C3,C3,C3] :=
  let atPoint : TensorMap [Vec n,Vec k,R0,Vec 3,Vec 3,Vec 3] [Vec n,Vec k,R0,Vec 3] :=
    tensorMap [z,q,σ,y,_v,_w] => yieldTensors [z,q,σ,y]
  let geometry : TensorMap [Vec n,Vec k,R0,Vec 3,Vec 3,Vec 3] [Vec 3,Vec 3,Vec 3,R0,R0] :=
    tensorMap [z,_q,_σ,y,v,w] =>
      letTensor L : R0 := entry z 0;
      letTensor sq : R0 := ∑ᵀ over [y[j] as a] => a^2;
      letTensor r : R0 := ∑ᵀ over [sq] => Expr.sqrt sq;
      yieldTensors [y,v,w,r,L]
  ((atPoint.pipeMaps f).pairMaps (geometry.pipeMaps cartesianChartHess)).pipeMaps ReducedJet.directional

/-- The reduced value and its Cartesian directional derivatives at one
ordinary packed velocity member, in order value, dv, dw and dvdw. -/
def memberReducedHess (c : Chart) (rep : Member) :
    TensorMap [rep.localData c,Vec c.parameters,R0,Vec 3,Vec 3,Vec 3] [C3,C3,C3,C3] :=
  match rep with
  | .nonaxis g key _ _ _ =>
    let s := layout c g
    reducedDirectional (ReducedJet.nonaxisKey s key (movedSlopeJet s key))
  | .axis g high l j _ _ =>
    let s := layout c g
    let key : Key := ⟨0,l,j,0,high⟩
    reducedDirectional (ReducedJet.axisKey s c.originDegree high c.wholeOrigin (movedSlopeJet s key))

end AlpogeBuckmaster.Translation.ProfileField
