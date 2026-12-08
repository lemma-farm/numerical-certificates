import Certificate.CoefficientEnclosureInputs
import Certificate.CoefficientEnclosureAggregate
import Certificate.CoefficientEnclosureHarmonics
import Certificate.CoefficientPhysical
import Certificate.CoefficientQueries

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure
open NumericalCertificates RealNode ComplexNode InstanceData ModeCoverLabels
open WeightEnclosure.Cumulative
open Breakdown.CertCell

private def coefficientCommon (s : Reduction.Layout n width c e m) :
    TensorMap (CoefficientArgs s) CommonPhysical :=
  (coefficientWeightPoint s).pipeMaps (commonPhysicalMap s.weights.weights s.weights.bounds)

private def vorticityBounds : TensorMap CommonPhysical [R0,R0] :=
  tensorMap [_c,_cμ,sV,sGV] => yieldTensors [sV,sGV]

private def muConstant : TensorMap CommonPhysical [R0] :=
  tensorMap [_c,cμ,_sV,_sGV] => yieldTensors [cμ]

/-- Coefficient inputs from the decoded parameter, the weight block and a
chosen family of label or setwise interaction samples. -/
def packedCoefficientMap (s : Reduction.Layout n width c e m)
    (query : TensorMap Γ (CoefficientArgs s)) (cls : Fin c)
    (interactE : Fin e → TensorMap Γ EpsInteraction)
    (interactM : Fin m → TensorMap Γ MuInteraction) : TensorMap Γ CoefficientOutputs :=
  let W := s.weights.weights
  let B := s.weights.bounds
  let point := query.pipeMaps (coefficientWeightPoint s)
  let common := query.pipeMaps (coefficientCommon s)
  let sv := common.pipeMaps vorticityBounds
  let mu := (common.pipeMaps muConstant).pairMaps (point.pipeMaps (harmonicSumMap W.length B))
  let globals := (point.pipeMaps (classPhysicalMap W cls)).pairMaps
    (common.pairMaps (query.pipeMaps (coefficientWeight s)))
  let epsInputs : Fin e → TensorMap Γ EpsArgs := fun i =>
    ((point.pipeMaps (epsPhysicalMap W B i)).pairMaps
      ((query.pipeMaps (coefficientEpsFrame s i)).pairMaps ((interactE i).pairMaps sv))).pipeMaps epsPacket
  let muInputs : Fin m → TensorMap Γ MuArgs := fun i =>
    ((point.pipeMaps (muPhysicalMap W B i)).pairMaps
      ((query.pipeMaps (coefficientMuFrame s i)).pairMaps ((interactM i).pairMaps mu))).pipeMaps muPacket
  coefficientMap epsInputs muInputs (globals.pipeMaps coefficientGlobalPacket)

private def resolvedEpsInteraction (s : Reduction.Layout n width c e m) (ξ : Label) (i : Fin e) :
    TensorMap (CoefficientArgs s) EpsInteraction :=
  let W := s.weights.weights
  let B := s.weights.bounds
  let harm := (coefficientWeightPoint s).pipeMaps (epsHarmonicMap W B ξ i)
  let freq := ((coefficientPeriod s).pairMaps (coefficientEpsFrame s i)).pipeMaps (frequencyMagnitude ξ)
  (harm.pairMaps freq).pipeMaps epsWithFrequency

private def resolvedMuInteraction (s : Reduction.Layout n width c e m) (ξ : Label) (i : Fin m) :
    TensorMap (CoefficientArgs s) MuInteraction :=
  let W := s.weights.weights
  let B := s.weights.bounds
  let harm := (coefficientWeightPoint s).pipeMaps (muHarmonicMap W B ξ i)
  let freq := ((coefficientPeriod s).pairMaps (coefficientMuFrame s i)).pipeMaps (frequencyMagnitude ξ)
  (harm.pairMaps freq).pipeMaps muWithFrequency

/-- The resolved labels are finite and belong to the cover layout. Their
classes and exact harmonic masks can be computed when constructing the map. -/
def packedResolvedCoefficientMap (s : Reduction.Layout n width c e m) (ι : Label) :
    TensorMap (CoefficientArgs s) CoefficientOutputs :=
  let ξ := labelHarmonic ProfileKey.azimuthOrder ι
  let ident : TensorMap (CoefficientArgs s) (CoefficientArgs s) :=
    tensorMap [w,seed,ε,r,z] => yieldTensors [w,seed,ε,r,z]
  packedCoefficientMap s ident (s.weights.weights.classOf ξ)
    (resolvedEpsInteraction s ξ) (resolvedMuInteraction s ξ)

end AlpogeBuckmaster.Translation.CoefficientEnclosure
