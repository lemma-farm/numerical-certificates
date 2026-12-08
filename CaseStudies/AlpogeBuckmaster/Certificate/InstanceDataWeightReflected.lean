import Certificate.InstanceDataReflection
import Certificate.InstanceDataWeightMirror

namespace AlpogeBuckmaster.Translation.InstanceData
open NumericalCertificates ComplexNode WeightEnclosure

def etaMirrorCheck (src dst : MuLayout width) : Region (CVec width) [R0] :=
  ⟨[[]],tensorMap [w,ε] =>
    letTensor a : R0 := CellRows.endpoint w src.eta;
    letTensor b : R0 := CellRows.endpoint w dst.eta;
    letTensor margin : R0 := ∑ᵀ over [a,b,ε] => ε-|a-b|;
    yieldTensors [margin]⟩

def classChecks (s : WeightEnclosure.Layout width c nE nM) (m : Mirrors c nE nM)
    (i : Fin c) : List (Region (CVec width) [R0]) :=
  [InstanceDataWeightMirror.scalarCheck (s.strain i) (s.strain (m.classesOf i)),
   InstanceDataWeightMirror.scalarCheck (s.vorticity i) (s.vorticity (m.classesOf i))]

def epsChecks (src dst : EpsLayout width) : List (Region (CVec width) [R0]) :=
  InstanceDataWeightMirror.scalarCheck src.weight dst.weight ::
    (src.steps.zip dst.steps).map fun (a,b) => InstanceDataWeightMirror.stepCheck a b

def muChecks (src dst : MuLayout width) : List (Region (CVec width) [R0]) :=
  [InstanceDataWeightMirror.scalarCheck src.weight dst.weight,
   InstanceDataWeightMirror.stepCheck src.share dst.share,
   InstanceDataWeightMirror.stepCheck src.t4 dst.t4,
   etaMirrorCheck src dst]

def mirrorChecks (s : WeightEnclosure.Layout width c nE nM) (m : Mirrors c nE nM) :
    List (Region (CVec width) [R0]) :=
  let classes := (List.finRange c).flatMap (classChecks s m)
  let eps := (List.finRange nE).flatMap (fun i => epsChecks (s.eps i) (s.eps (m.eps i)))
  let mu := (List.finRange nM).flatMap (fun i => muChecks (s.mu i) (s.mu (m.mu i)))
  (reflectionCertificate s m).conclusion :: ((classes ++ eps) ++ mu)

/-- Both the weight conditions and their reflection checks use the same
packed coefficients, knots and step tables. -/
def reflectedWeightCertificate (s : WeightEnclosure.Layout width c nE nM) (m : Mirrors c nE nM) :
    Certificate (CVec width) [R0] where
  premise := (WeightEnclosure.certificate s).premise
  conclusion := (mirrorChecks s m).foldr Region.inter (WeightEnclosure.certificate s).conclusion

end AlpogeBuckmaster.Translation.InstanceData
