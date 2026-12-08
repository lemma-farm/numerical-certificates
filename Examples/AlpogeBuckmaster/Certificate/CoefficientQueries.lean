import Certificate.WeightEnclosureReductionPrograms
import Certificate.FarField

namespace AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
open NumericalCertificates RealNode ComplexNode InstanceData

abbrev CoefficientTests (k : ℕ) := [Vec k,R0,R0,R0]

abbrev CoefficientArgs (s : Reduction.Layout n width c e m) :=
  Reduction.Data s :: CoefficientTests (Parameters s)

/-- Reuse the enclosure input maps at a plane point with a fixed label. -/
def coefficientQuery (s : Reduction.Layout n width c e m) (ι : Label) :
    TensorMap (CoefficientArgs s) (Inputs s) :=
  let header : TensorMap (CoefficientArgs s) [Reduction.Data s,R0,Vec (Parameters s),R0] :=
    tensorMap [w,seed,ε,_r,_z] =>
      letTensor σ : R0 := ∑ᵀ over [] => 0;
      yieldTensors [w,ε,seed,σ]
  let plane : TensorMap (CoefficientArgs s) [Reduction.Data s,R0,R0] :=
    tensorMap [w,_seed,_ε,r,z] => yieldTensors [w,r,z]
  let tests : TensorMap (CoefficientArgs s) [Vec 3,Flags 2] :=
    tensorMap [_w,_seed,_ε,_r,_z] =>
      letTensor d : Vec 3 := ∑ᵀ (i) over [] => 0;
      letTensor label : Flags 2 := ∑ᵀ (i) over [] =>
        δ[i,0]*Expr.integer ι.1+δ[i,1]*Expr.integer ι.2;
      yieldTensors [d,label]
  header.pairMaps ((plane.pipeMaps (FarField.planePointMap (Reduction.Data s))).pairMaps tests)

def coefficientWeightPoint (s : Reduction.Layout n width c e m) :
    TensorMap (CoefficientArgs s) [CVec width,Vec 3] :=
  (coefficientQuery s (0,0)).pipeMaps (weightPoint s)

def coefficientPeriod (s : Reduction.Layout n width c e m) :
    TensorMap (CoefficientArgs s) [R0] :=
  (coefficientQuery s (0,0)).pipeMaps (periodQuery s)

def coefficientEpsFrame (s : Reduction.Layout n width c e m) (i : Fin e) :
    TensorMap (CoefficientArgs s) [R0] :=
  (coefficientQuery s (0,0)).pipeMaps (frameQuery s s.weights.epsFrame i)

def coefficientMuFrame (s : Reduction.Layout n width c e m) (i : Fin m) :
    TensorMap (CoefficientArgs s) [R0] :=
  (coefficientQuery s (0,0)).pipeMaps (frameQuery s s.weights.muFrame i)

def coefficientWeight (s : Reduction.Layout n width c e m) :
    TensorMap (CoefficientArgs s) [R0] :=
  (coefficientQuery s (0,0)).pipeMaps (scalarQuery s .weight)

end AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
