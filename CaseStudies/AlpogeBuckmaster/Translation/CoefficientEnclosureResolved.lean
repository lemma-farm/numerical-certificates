import Translation.CoefficientEnclosurePrograms
import Translation.CoefficientEnclosureHarmonics
import Translation.CoefficientPhysical
import Translation.CoefficientQueries

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure
open NumericalCertificates RealNode ComplexNode InstanceData ModeCover
open WeightEnclosure WeightEnclosure.Cumulative
open Breakdown Breakdown.CertCell Breakdown.PieceWeights Breakdown.CellLayerSystem
open TensorMap (pipeMaps_eval pairMaps_eval)
open private resolvedEpsInteraction resolvedMuInteraction
  from Certificate.CoefficientEnclosurePrograms
set_option maxHeartbeats 2400000
set_option maxRecDepth 2400

noncomputable section

variable {c : ℕ}

def resolvedProgramData (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s))
    (D : CellLayerData (Parameters s) (Fin c) e m) (q : Fin (Parameters s) → ℝ)
    (ι : ℤ × ℤ) (p : ℝ × ℝ) : PointData e m :=
  let W := s.weights.weights
  let B := s.weights.bounds
  let raw := Reduction.weightData s w
  let X := Reduction.paperInstance s w
  let cls := W.classOf (labelHarmonic D.azimuthOrder ι)
  (sampledPointData W B raw D X.epsFrame X.muFrame q ι p).withDerivativeSamples
    (packedDerivativeSamples W raw cls (planePoint p))

theorem resolvedProgramData_coefficients (s : Reduction.Layout n width c e m)
    (w : Tensor (Reduction.Data s)) (D : CellLayerData (Parameters s) (Fin c) e m)
    (q : Fin (Parameters s) → ℝ) (ι : ℤ × ℤ) (p : ℝ × ℝ) :
    (resolvedProgramData s w D q ι p).coefficients =
      packedDerivativeCoefficients s.weights.weights s.weights.bounds (Reduction.weightData s w) D
        (Reduction.paperInstance s w).epsFrame (Reduction.paperInstance s w).muFrame q ι p := rfl

theorem packedResolvedCoefficientMap_eval (s : Reduction.Layout n width c e m)
    (w : Tensor (Reduction.Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (Parameters s) (Fin c) e m) (count : D.mesh.count = n)
    (numbers : ReductionEntries (Parameters s)) (seed : Tensor (Vec (Parameters s)))
    (ε : ℝ) (ι : ℤ × ℤ) (p : ℝ × ℝ)
    (hpos : 0 < (decodeWeights s.weights.weights (Reduction.weightData s w)).chart.L0) :
    let q := enclosureParameter (shiftLayout s) (shiftData s w) seed
    let d := Reduction.decodedData s w reps D count numbers
    (packedResolvedCoefficientMap s ι).eval (coefficientEnv s w seed ε p) =
      coefficientOutputs ((resolvedProgramData s w d q ι p).coefficients) := by
  intro q d
  let W := s.weights.weights
  let b := s.weights.bounds
  let raw := Reduction.weightData s w
  let y := planePoint p
  let ξ := labelHarmonic ProfileKey.azimuthOrder ι
  let cls := W.classOf ξ
  have az : d.azimuthOrder = ProfileKey.azimuthOrder := rfl
  let X := Reduction.paperInstance s w
  let F := resolvedProgramData s w d q ι p
  let base := coefficientEnv s w seed ε p
  have basePoint : (coefficientWeightPoint s).eval base = derivativeEnv raw y :=
    coefficientWeightPoint_eval s w seed ε p
  have baseE (i : Fin e) : (coefficientEpsFrame s i).eval base = scalarArgs [(F.eps i).frame] := by
    rw [coefficientEpsFrame_eval s w i seed ε p]
    simp only [F, resolvedProgramData, sampledPointData, PointData.withDerivativeSamples,
      exactPointData, pointData, epsPoint]
    rfl
  have baseM (i : Fin m) : (coefficientMuFrame s i).eval base = scalarArgs [(F.mu i).frame] := by
    rw [coefficientMuFrame_eval s w i seed ε p]
    simp only [F, resolvedProgramData, sampledPointData, PointData.withDerivativeSamples,
      exactPointData, pointData, muPoint]
    rfl
  have basePeriod : (coefficientPeriod s).eval base = scalarArgs [d.cert.period q] :=
    coefficientPeriod_eval s w reps D count numbers seed ε p
  have eps (i : Fin e) : (epsPhysicalMap W b i).eval (derivativeEnv raw y) = (F.eps i).physicalPacket := by
    rw [epsPhysicalMap_eval W b i raw (X.epsFrame q) (X.muFrame q) y hpos]
    simp only [F, resolvedProgramData, PointData.withDerivativeSamples, sampledPointData,
      exactPointData, pointData, epsPoint, EpsPoint.physicalPacket, epsPhysicalArgs,
      packedDerivativeSamples, y, ModeCover.scalarArgs]
    rfl
  have mu (i : Fin m) : (muPhysicalMap W b i).eval (derivativeEnv raw y) = (F.mu i).physicalPacket := by
    rw [muPhysicalMap_eval W b i raw (X.epsFrame q) (X.muFrame q) y hpos]
    simp only [F, resolvedProgramData, PointData.withDerivativeSamples, sampledPointData,
      exactPointData, pointData, muPoint, MuPoint.physicalPacket, muPhysicalArgs,
      packedDerivativeSamples, y, ModeCover.scalarArgs]
    rfl
  have clazz : (classPhysicalMap W cls).eval (derivativeEnv raw y) =
      scalarArgs [F.convD,F.convZ,F.hessD,F.hessZ] := by
    rw [classPhysicalMap_eval W cls raw y hpos,
      decodedClassPhysical_eq W b cls raw (X.epsFrame q) (X.muFrame q) y]
    simp only [F, resolvedProgramData, PointData.withDerivativeSamples, sampledPointData,
      exactPointData, pointData, classPhysicalArgs, y, ModeCover.scalarArgs]
    rfl
  have ef (i : Fin e) : (resolvedEpsInteraction s ξ i).eval base = (F.eps i).interactionPacket := by
    let E := F.eps i
    have harm : (epsHarmonicMap W b ξ i).eval (derivativeEnv raw y) =
        scalarArgs [E.member,E.inward 0,E.inward 1,E.inward 2,E.inward 3,
          E.outward 0,E.outward 1,E.outward 2,E.outward 3] := by
      change (epsHarmonicMap W b ξ i).eval (harmonicQuery raw y) = _
      rw [epsHarmonicMap_eval W b ξ i raw y (decodeWeights W raw).chart rfl]
      simp only [E,F,resolvedProgramData,PointData.withDerivativeSamples,sampledPointData,
        exactPointData,pointData,epsPoint,ModeCover.scalarArgs,az]
      rfl
    have fq : (frequencyMagnitude ξ).eval (scalarArgs [d.cert.period q,E.frame]) =
        scalarArgs [E.frequency] := by
      rw [frequencyMagnitude_eval]
      simp only [E,F,resolvedProgramData,PointData.withDerivativeSamples,sampledPointData,
        exactPointData,pointData,epsPoint]
      rfl
    unfold resolvedEpsInteraction
    simp only [pipeMaps_eval,pairMaps_eval,basePoint,basePeriod,baseE i]
    change epsWithFrequency.eval
      (((epsHarmonicMap W b ξ i).eval (derivativeEnv raw y)).append
        ((frequencyMagnitude ξ).eval (scalarArgs [d.cert.period q,E.frame]))) = _
    rw [harm,fq]
    exact epsWithFrequency_eval E
  have mf (i : Fin m) : (resolvedMuInteraction s ξ i).eval base = (F.mu i).interactionPacket := by
    let M := F.mu i
    have harm : (muHarmonicMap W b ξ i).eval (derivativeEnv raw y) =
        scalarArgs [M.member,M.inwardW,M.inwardGrad,M.outwardW,M.outwardGrad] := by
      change (muHarmonicMap W b ξ i).eval (harmonicQuery raw y) = _
      rw [muHarmonicMap_eval W b ξ i raw y (decodeWeights W raw).chart rfl]
      simp only [M,F,resolvedProgramData,PointData.withDerivativeSamples,sampledPointData,
        exactPointData,pointData,muPoint,ModeCover.scalarArgs,az]
      rfl
    have fq : (frequencyMagnitude ξ).eval (scalarArgs [d.cert.period q,M.frame]) =
        scalarArgs [M.frequency] := by
      rw [frequencyMagnitude_eval]
      simp only [M,F,resolvedProgramData,PointData.withDerivativeSamples,sampledPointData,
        exactPointData,pointData,muPoint]
      rfl
    unfold resolvedMuInteraction
    simp only [pipeMaps_eval,pairMaps_eval,basePoint,basePeriod,baseM i]
    change muWithFrequency.eval
      (((muHarmonicMap W b ξ i).eval (derivativeEnv raw y)).append
        ((frequencyMagnitude ξ).eval (scalarArgs [d.cert.period q,M.frame]))) = _
    rw [harm,fq]
    exact muWithFrequency_eval M
  have common : (commonPhysicalMap W b).eval (derivativeEnv raw y) =
      scalarArgs [F.c,F.cμ,F.supVort,F.supGradVort] := by
    rw [commonPhysicalMap_eval W b raw y]
    simp only [F,resolvedProgramData,PointData.withDerivativeSamples,sampledPointData,
      exactPointData,pointData,commonPhysicalArgs,y,ModeCover.scalarArgs]
    rfl
  have sum : (harmonicSumMap W.length b).eval (derivativeEnv raw y) = scalarArgs [F.harmonicSum] := by
    change (harmonicSumMap W.length b).eval (harmonicQuery raw y) = _
    rw [harmonicSumMap_eval W.length b raw y (decodeWeights W raw).chart rfl]
    simp only [F,resolvedProgramData,PointData.withDerivativeSamples,sampledPointData,
      exactPointData,pointData,y,ModeCover.scalarArgs]
    rfl
  have wt : (coefficientWeight s).eval base = scalarArgs [F.weight] :=
    coefficientWeight_eval s w reps D count numbers seed ε p
  unfold packedResolvedCoefficientMap
  exact packedCoefficientMap_eval s _ cls _ _ base base (derivativeEnv raw y) F rfl basePoint baseE baseM
    wt eps mu clazz common sum ef mf

end
end AlpogeBuckmaster.Translation.CoefficientEnclosure
