import Certificate.CoefficientEnclosurePrograms
import Translation.CoefficientEnclosureInputs
import Translation.CoefficientEnclosureAggregate

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure
open NumericalCertificates RealNode ComplexNode InstanceData ModeCover
open WeightEnclosure WeightEnclosure.Cumulative
open Breakdown Breakdown.CertCell Breakdown.PieceWeights Breakdown.CellLayerSystem
open TensorMap (pipeMaps_eval pairMaps_eval)
open private coefficientCommon vorticityBounds muConstant
  from Certificate.CoefficientEnclosurePrograms
set_option maxHeartbeats 1200000

noncomputable section

variable {c : ℕ}

/-- The point and setwise compilers share the scalar packet layout, parameter
projection, derivative formulas and coefficient arithmetic. -/
theorem packedCoefficientMap_eval (s : Reduction.Layout n width c e m)
    (query : TensorMap Γ (CoefficientArgs s)) (cls : Fin c)
    (interactE : Fin e → TensorMap Γ EpsInteraction) (interactM : Fin m → TensorMap Γ MuInteraction)
    (env : Tuple Tensor Γ) (base : Tuple Tensor (CoefficientArgs s))
    (point : Tuple Tensor (DerivativeQuery width)) (p : PointData e m)
    (qeval : query.eval env = base)
    (physical : (coefficientWeightPoint s).eval base = point)
    (ef : ∀ i, (coefficientEpsFrame s i).eval base = scalarArgs [(p.eps i).frame])
    (mf : ∀ i, (coefficientMuFrame s i).eval base = scalarArgs [(p.mu i).frame])
    (wt : (coefficientWeight s).eval base = scalarArgs [p.weight])
    (he : ∀ i, (epsPhysicalMap s.weights.weights s.weights.bounds i).eval point =
      (p.eps i).physicalPacket)
    (hm : ∀ i, (muPhysicalMap s.weights.weights s.weights.bounds i).eval point =
      (p.mu i).physicalPacket)
    (hc : (classPhysicalMap s.weights.weights cls).eval point =
      scalarArgs [p.convD,p.convZ,p.hessD,p.hessZ])
    (hg : (commonPhysicalMap s.weights.weights s.weights.bounds).eval point =
      scalarArgs [p.c,p.cμ,p.supVort,p.supGradVort])
    (hs : (harmonicSumMap s.weights.weights.length s.weights.bounds).eval point =
      scalarArgs [p.harmonicSum])
    (es : ∀ i, (interactE i).eval env = (p.eps i).interactionPacket)
    (ms : ∀ i, (interactM i).eval env = (p.mu i).interactionPacket) :
    (packedCoefficientMap s query cls interactE interactM).eval env = coefficientOutputs p.coefficients := by
  have common : (coefficientCommon s).eval base =
      scalarArgs [p.c,p.cμ,p.supVort,p.supGradVort] := by
    rw [coefficientCommon,pipeMaps_eval,physical,hg]
  have vb : vorticityBounds.eval (scalarArgs [p.c,p.cμ,p.supVort,p.supGradVort]) =
      scalarArgs [p.supVort,p.supGradVort] := rfl
  have mc : muConstant.eval (scalarArgs [p.c,p.cμ,p.supVort,p.supGradVort]) =
      scalarArgs [p.cμ] := rfl
  unfold packedCoefficientMap
  apply coefficientMap_eval _ _ _ env p
  · intro i
    simp only [pipeMaps_eval,pairMaps_eval,qeval,physical,he i,ef i,es i,common,vb]
    exact epsPacket_eval (p.eps i) p.supVort p.supGradVort
  · intro i
    simp only [pipeMaps_eval,pairMaps_eval,qeval,physical,hm i,mf i,ms i,common,mc,hs]
    exact muPacket_eval (p.mu i) p.cμ p.harmonicSum
  · simp only [pipeMaps_eval,pairMaps_eval,qeval,physical,hc,common,wt]
    exact coefficientGlobalPacket_eval p

end
end AlpogeBuckmaster.Translation.CoefficientEnclosure
