import Translation.CoefficientCoverPointQuery
import Translation.CoefficientCoverTables
import Translation.CoefficientEnclosurePrograms
import Translation.CoefficientEnclosureHarmonics
import Translation.CoefficientPhysical

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure
open NumericalCertificates RealNode ComplexNode ModeCover InstanceData
open WeightEnclosure WeightEnclosure.Cumulative
open Breakdown Breakdown.CertCell Breakdown.CertCell.Instance Breakdown.CellLayerSystem
open TensorMap (pipeMaps_eval)
noncomputable section

theorem withZeroCross_eval (a : ModeCoefficients) :
    withZeroCross.eval (coefficientOutputs a) =
      scalarArgs [a.hess,a.curlHess,a.curl,a.strain,a.velocity,0] := rfl

/-- The setwise evaluator reads the cover table and the weight block through
the same parent tensor and uses the native lower-coefficient formula. -/
theorem packedSetCoefficientMap_eval (s : Reduction.Layout n width c e m)
    (project : TensorMap [P] [Reduction.Data s]) (tables : TensorMap [P] [CVec tableWidth])
    (layout : ModeCoverLabels.Layout e m) (b : layout.Bucket) (cls : Fin c)
    (length : Fin tableWidth) (piece : PieceLayout tableWidth e m)
    (parent : Tensor P) (w : Tensor (Reduction.Data s)) (table : Tensor (CVec tableWidth))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (Parameters s) (Fin c) e m)
    (count : D.mesh.count = n) (numbers : ReductionEntries (Parameters s))
    (seed : Tensor (Vec (Parameters s))) (ε : ℝ) (p : ℝ × ℝ)
    (hProject : project.eval (.cons parent .nil) = .cons w .nil)
    (hTables : tables.eval (.cons parent .nil) = .cons table .nil)
    (hLength : (decodeWeights s.weights.weights (Reduction.weightData s w)).chart.L0 =
      (table (vecCoord length)).re)
    (hpos : 0 < (decodeWeights s.weights.weights (Reduction.weightData s w)).chart.L0) :
    let q := enclosureParameter (shiftLayout s) (shiftData s w) seed
    let d := Reduction.decodedData s w reps D count numbers
    let W := s.weights.weights
    let B := s.weights.bounds
    let raw := Reduction.weightData s w
    let X := Reduction.paperInstance s w
    let chart := (decodeWeights W raw).chart
    let bounds := layout.pieceBounds b cls (piece.decode table chart)
    (packedSetCoefficientMap s project tables layout b cls length piece).eval (coverEnv parent seed ε p) =
      coefficientOutputs (pointModeCoefficients (packedLowPointCoefficients W B raw d
        X.epsFrame X.muFrame q bounds p)) := by
  intro q d W B raw X chart bounds
  let y := planePoint p
  let M := sampledPieces W B raw (X.epsFrame q) (X.muFrame q)
  let h := sampledBounds W.length B raw chart
  let F := (lowPointData bounds M h d.cert.weightFn p).withDerivativeSamples
    (packedDerivativeSamples W raw cls y)
  let env := coverEnv parent seed ε p
  let base := coefficientEnv s w seed ε p
  have parentEval : (coefficientParent s project).eval env = base :=
    coefficientParent_eval s project parent w seed ε p hProject
  have pointEval : (tablePoint (Parameters s) tables).eval env = FarField.planeInput table p :=
    tablePoint_eval (Parameters s) tables parent table seed ε p hTables
  have physical : (coefficientWeightPoint s).eval base = derivativeEnv raw y :=
    coefficientWeightPoint_eval s w seed ε p
  have ef (i : Fin e) : (coefficientEpsFrame s i).eval base = scalarArgs [(F.eps i).frame] :=
    coefficientEpsFrame_eval s w i seed ε p
  have mf (i : Fin m) : (coefficientMuFrame s i).eval base = scalarArgs [(F.mu i).frame] :=
    coefficientMuFrame_eval s w i seed ε p
  have eps (i : Fin e) : (epsPhysicalMap W B i).eval (derivativeEnv raw y) = (F.eps i).physicalPacket := by
    rw [epsPhysicalMap_eval W B i raw (X.epsFrame q) (X.muFrame q) y hpos]
    simp only [F, PointData.withDerivativeSamples, lowPointData, pointData, epsPoint,
      EpsPoint.physicalPacket, epsPhysicalArgs, packedDerivativeSamples, y, M, ModeCover.scalarArgs]
  have mu (i : Fin m) : (muPhysicalMap W B i).eval (derivativeEnv raw y) = (F.mu i).physicalPacket := by
    rw [muPhysicalMap_eval W B i raw (X.epsFrame q) (X.muFrame q) y hpos]
    simp only [F, PointData.withDerivativeSamples, lowPointData, pointData, muPoint,
      MuPoint.physicalPacket, muPhysicalArgs, packedDerivativeSamples, y, M, ModeCover.scalarArgs]
  have clazz : (classPhysicalMap W cls).eval (derivativeEnv raw y) =
      scalarArgs [F.convD,F.convZ,F.hessD,F.hessZ] := by
    rw [classPhysicalMap_eval W cls raw y hpos,
      decodedClassPhysical_eq W B cls raw (X.epsFrame q) (X.muFrame q) y]
    rfl
  have ie (i : Fin e) :
      ((tablePoint (Parameters s) tables).pipeMaps (piece.epsSetMap length layout b i)).eval env =
        (F.eps i).interactionPacket := by
    rw [pipeMaps_eval,pointEval,piece.epsSetMap_eval length layout b i cls table chart hLength p]
    simp only [F, PointData.withDerivativeSamples, lowPointData, pointData, epsPoint,
      EpsPoint.interactionPacket, bounds]
  have im (i : Fin m) :
      ((tablePoint (Parameters s) tables).pipeMaps (piece.muSetMap length layout b i)).eval env =
        (F.mu i).interactionPacket := by
    rw [pipeMaps_eval,pointEval,piece.muSetMap_eval length layout b i cls table chart hLength p]
    simp only [F, PointData.withDerivativeSamples, lowPointData, pointData, muPoint,
      MuPoint.interactionPacket, bounds]
  change (packedSetCoefficientMap s project tables layout b cls length piece).eval env =
    coefficientOutputs F.coefficients
  unfold packedSetCoefficientMap
  refine packedCoefficientMap_eval s _ cls _ _ env base (derivativeEnv raw y) F parentEval physical ef mf
    ?_ eps mu clazz ?_ ?_ ie im
  · rw [coefficientWeight_eval s w reps D count numbers seed ε p]
    simp only [F, PointData.withDerivativeSamples, lowPointData, pointData, ModeCover.scalarArgs, d]
  · rw [commonPhysicalMap_eval W B raw y]
    simp only [F, PointData.withDerivativeSamples, lowPointData, pointData,
      commonPhysicalArgs, M, h, y, chart, sampledPieces, WeightValues.pieces, ModeCover.scalarArgs]
  · change (harmonicSumMap W.length B).eval (harmonicQuery raw y) = _
    rw [harmonicSumMap_eval W.length B raw y chart rfl]
    simp only [F, PointData.withDerivativeSamples, lowPointData, pointData, h, y, ModeCover.scalarArgs]

end
end AlpogeBuckmaster.Translation.CoefficientEnclosure
