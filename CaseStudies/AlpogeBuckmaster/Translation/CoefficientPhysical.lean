import Certificate.CoefficientPhysical
import Translation.CoefficientEnclosureWeightDerivatives
import Translation.WeightDerivativeBoundMap
import Translation.WeightDerivativeShareStep
import Translation.WeightEnclosureScalarEvaluation
import Translation.WeightEnclosureClass

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure
open NumericalCertificates RealNode ComplexNode
open Breakdown Breakdown.CertCell Breakdown.CertCell.Instance
open WeightEnclosure
open private physicalReal from Certificate.CoefficientPhysical
noncomputable section

def epsPhysicalArgs (p : EpsPiece) (dw : ℝ) (y : Space) : Tuple Tensor EpsPhysical :=
  .cons (fun _ => p.wt y) (.cons (fun _ => dw) (.cons (fun _ => p.share1 y)
    (.cons (fun _ => p.share2 y) (.cons (fun _ => p.len y) (.cons (fun _ => p.t0 y)
      (.cons (fun _ => p.t1 y) (.cons (fun _ => p.t2 y) (.cons (fun _ => p.t3 y)
        (.cons (fun _ => p.scale y) (.cons (fun _ => p.speed y) .nil))))))))))

def muPhysicalArgs (p : MuPiece) (dw : ℝ) (y : Space) : Tuple Tensor MuPhysical :=
  .cons (fun _ => p.wt y) (.cons (fun _ => dw) (.cons (fun _ => p.share y)
    (.cons (fun _ => p.t4 y) (.cons (fun _ => p.eta) (.cons (fun _ => p.speed y) .nil)))))

def classPhysicalArgs (convD convZ hessD hessZ : ℝ) : Tuple Tensor ClassPhysical :=
  .cons (fun _ => convD) (.cons (fun _ => convZ)
    (.cons (fun _ => hessD) (.cons (fun _ => hessZ) .nil)))

def commonPhysicalArgs (c cμ supVort supGradVort : ℝ) : Tuple Tensor CommonPhysical :=
  .cons (fun _ => c) (.cons (fun _ => cμ)
    (.cons (fun _ => supVort) (.cons (fun _ => supGradVort) .nil)))

private theorem physicalReal_eval (i : Fin width) (w : Tensor (CVec width)) (y : Space) :
    (physicalReal i).eval (derivativeEnv w y) = .cons (fun _ => readReal w i) .nil := by
  let env := derivativeEnv w y
  change Tuple.cons (F := Tensor) (a := R0) ((CellRows.endpoint .here i.val).eval env) .nil = _
  apply congrArg (fun f : Tensor R0 => Tuple.cons f (.nil : Tuple Tensor []))
  funext o
  exact CellRows.endpoint_eval .here env i o

private theorem physicalScalar_eval (s : Layout width c e m) (t : ScalarBlock width) (d : ℕ)
    (w : Tensor (CVec width)) (y : Space) :
    (chartScalarInput s.length t d).eval (derivativeEnv w y) =
      .cons (fun _ => (decodeScalar t d w).eval (decodeWeights s w).chart y) .nil :=
  chartScalarInput_eval s.length t d w y (decodeWeights s w).chart rfl

private theorem physicalGradient_eval (s : Layout width c e m) (t : ScalarBlock width) (d : ℕ)
    (w : Tensor (CVec width)) (y : Space) (hpos : 0 < (decodeWeights s w).chart.L0) :
    (packedGradientBoundMap s.length t d).eval (derivativeEnv w y) =
      .cons (fun _ => packedGradientBound (decodeWeights s w).chart t w d y) .nil :=
  packedGradientBoundMap_eval s.length t d w (decodeWeights s w).chart y rfl hpos

private theorem physicalHessian_eval (s : Layout width c e m) (t : ScalarBlock width)
    (w : Tensor (CVec width)) (y : Space) (hpos : 0 < (decodeWeights s w).chart.L0) :
    (packedHessianBoundMap s.length t).eval (derivativeEnv w y) =
      .cons (fun _ => packedHessianBound (decodeWeights s w).chart t w y) .nil :=
  packedHessianBoundMap_eval s.length t w (decodeWeights s w).chart y rfl hpos

private theorem physicalStep_eval (s : Layout width c e m) (t : StepBlock width)
    (w : Tensor (CVec width)) (y : Space) :
    (chartStepInput s.length t).eval (derivativeEnv w y) =
      .cons (fun _ => (decodeStep t w).eval (decodeWeights s w).chart y) .nil :=
  chartStepInput_eval s.length t w y (decodeWeights s w).chart rfl

private theorem physicalBound_eval (s : Layout width c e m) (t : ChartBoundLayout width)
    (w : Tensor (CVec width)) (y : Space) :
    (chartBoundInput s.length t).eval (derivativeEnv w y) =
      .cons (fun _ => chartSample s.length t w y) .nil := by
  have sample := chartSample_eq s.length t w (decodeWeights s w).chart rfl y
  rw [sample]
  exact chartBoundInput_eval s.length t w y (decodeWeights s w).chart rfl

theorem epsPhysicalMap_eval (s : Layout width c e m) (b : BoundLayout width e m) (i : Fin e)
    (w : Tensor (CVec width)) (ef : Fin e → ℝ) (mf : Fin m → ℝ) (y : Space)
    (hpos : 0 < (decodeWeights s w).chart.L0) :
    (epsPhysicalMap s b i).eval (derivativeEnv w y) =
      epsPhysicalArgs ((sampledPieces s b w ef mf).epsP i)
        (packedGradientBound (decodeWeights s w).chart (s.eps i).weight w 1 y) y := by
  simp only [epsPhysicalMap, TensorMap.pairMaps_eval, physicalScalar_eval s, physicalGradient_eval s _ _ _ _ hpos,
    physicalStep_eval s, physicalBound_eval s, Tuple.append, epsPhysicalArgs, sampledPieces,
    WeightValues.pieces, WeightValues.epsPiece, packedSelectedCell_eval]
  rfl

theorem muPhysicalMap_eval (s : Layout width c e m) (b : BoundLayout width e m) (i : Fin m)
    (w : Tensor (CVec width)) (ef : Fin e → ℝ) (mf : Fin m → ℝ) (y : Space)
    (hpos : 0 < (decodeWeights s w).chart.L0) :
    (muPhysicalMap s b i).eval (derivativeEnv w y) =
      muPhysicalArgs ((sampledPieces s b w ef mf).muP i)
        (packedGradientBound (decodeWeights s w).chart (s.mu i).weight w 2 y) y := by
  simp only [muPhysicalMap, TensorMap.pairMaps_eval, physicalScalar_eval s, physicalGradient_eval s _ _ _ _ hpos,
    physicalStep_eval s, physicalReal_eval, physicalBound_eval s, Tuple.append, muPhysicalArgs, sampledPieces,
    WeightValues.pieces, WeightValues.muPiece, packedSelectedCell_eval]
  rfl

/-- The data read by a class row agree with the scalar weights and the
corresponding entries of `packedDerivativeSamples`. -/
def decodedClassPhysical (s : Layout width c e m) (i : Fin c) (w : Tensor (CVec width)) (y : Space) :
    Tuple Tensor ClassPhysical :=
  let W := decodeWeights s w
  let d := packedDerivativeSamples s w i y
  classPhysicalArgs ((W.strainWeight i).eval W.chart y) ((W.vorticityWeight i).eval W.chart y) d.convD d.convZ

theorem decodedClassPhysical_eq (s : Layout width c e m) (b : BoundLayout width e m) (i : Fin c)
    (w : Tensor (CVec width)) (ef : Fin e → ℝ) (mf : Fin m → ℝ) (y : Space) :
    let M := sampledPieces s b w ef mf
    let d := packedDerivativeSamples s w i y
    decodedClassPhysical s i w y = classPhysicalArgs (M.convD i y) (M.convZ i y) d.convD d.convZ := by
  simp only [decodedClassPhysical, sampledPieces, packedSelectedCell_eval]
  rfl

theorem classPhysicalMap_eval (s : Layout width c e m) (i : Fin c)
    (w : Tensor (CVec width)) (y : Space) (hpos : 0 < (decodeWeights s w).chart.L0) :
    (classPhysicalMap s i).eval (derivativeEnv w y) = decodedClassPhysical s i w y := by
  simp only [classPhysicalMap, TensorMap.pairMaps_eval, physicalScalar_eval s, physicalHessian_eval s _ _ _ hpos,
    Tuple.append]
  rfl

theorem labelClassPhysicalMap_eval (s : Layout width c e m)
    (w : Tensor (CVec width)) (y : Space) (ξ : Label) (hpos : 0 < (decodeWeights s w).chart.L0) :
    (labelClassPhysicalMap s).eval
      (.cons w (.cons (fun u => y (u 0)) (.cons (classQueryLabel ξ) .nil))) =
      decodedClassPhysical s ((decodeWeights s w).classOf ξ) w y := by
  calc
    _ = (classPhysicalMap s (s.classOf ξ)).eval (derivativeEnv w y) := by
      simp only [labelClassPhysicalMap, classPhysicalMap, TensorMap.pairMaps_eval, selectClassMap_eval, derivativeEnv]
    _ = _ := classPhysicalMap_eval s (s.classOf ξ) w y hpos

theorem commonPhysicalMap_eval (s : Layout width c e m) (b : BoundLayout width e m)
    (w : Tensor (CVec width)) (y : Space) :
    let W := decodeWeights s w
    let h := sampledBounds s.length b w W.chart
    (commonPhysicalMap s b).eval (derivativeEnv w y) =
      commonPhysicalArgs W.c W.cμ (h.supVort y) (h.supGradVort y) := by
  simp only [commonPhysicalMap, TensorMap.pairMaps_eval, physicalReal_eval, physicalBound_eval s, Tuple.append]
  simp only [commonPhysicalArgs, decodeWeights, sampledBounds]

end
end AlpogeBuckmaster.Translation.CoefficientEnclosure
