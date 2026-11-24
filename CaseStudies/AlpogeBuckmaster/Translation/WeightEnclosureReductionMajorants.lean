import Translation.WeightEnclosureReductionPrograms
import Translation.WeightDerivativeShareHat
import Translation.WeightEnclosureClassScalar

namespace AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell Breakdown.CertCell.Instance
open Breakdown.CellLayerSystem InstanceData
open TensorMap (pairMaps_eval pipeMaps_eval)
noncomputable section

theorem validWeights (s : Reduction.Layout n width c e m) (w : (Reduction.certificate s).witness) :
    IsWeightValues (decodeWeights s.weights.weights (Reduction.weightData s w.val)) :=
  let f := ModelLink.instanceWitness (Reduction.modelLayout s) s.weights s.forms (Reduction.modes s)
    (Reduction.modelPins s) (Reduction.modelWitness s w)
  isWeightValues s.weights.weights s.forms
    (fullShapeWitness (Reduction.rowLayout s) s.weights s.forms (Reduction.modes s) (Reduction.modelPins s) f)

theorem epsGradSumQuery_read (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s))
    (valid : IsWeightValues (decodeWeights s.weights.weights (Reduction.weightData s w)))
    (ef : Fin e → ℝ) (mf : Fin m → ℝ) (es : Fin e → Space → ℝ) (ms : Fin m → Space → ℝ)
    (seed : Tensor (Vec (Parameters s))) (ε σ : ℝ) (y d : Space) (ι : Label) :
    let W := decodeWeights s.weights.weights (Reduction.weightData s w)
    SumMajorizes ((epsGradSumQuery s).eval (query s w seed ε σ y d ι))
      (fun j => PieceWeights.wtGrad ((W.pieces ef mf es ms).epsP j).wt y)
      (ShiftEnclosure.packedEntry (shiftData s w) 0 ScalarField.epsGradSup.column) ε := by
  intro W
  let t := s.weights.weights
  let raw := Reduction.weightData s w
  let a (i : Fin e) := packedGradientBound W.chart (t.eps i).weight raw 1 y
  refine ⟨a,?_,?_⟩
  · have sample (j : Fin e) :
        ((weightPoint s).pipeMaps (packedGradientBoundMap t.length (t.eps j).weight 1)).eval
          (query s w seed ε σ y d ι) = .cons (fun _ => a j) .nil := by
      simp only [weightPoint,pairMaps_eval,pipeMaps_eval]
      change (packedGradientBoundMap t.length (t.eps j).weight 1).eval
        (((weightInput s).eval (.cons w .nil)).append (.cons (vector y) .nil : Tuple Tensor [Vec 3])) = _
      rw [weightInput_eval]
      exact packedGradientBoundMap_eval t.length (t.eps j).weight 1 raw W.chart y rfl valid.chart_valid.L0_pos
    let env := query s w seed ε σ y d ι
    let programs (j : Fin e) :=
      (weightPoint s).pipeMaps (packedGradientBoundMap t.length (t.eps j).weight 1)
    have read := scalarVector_eval e programs env a sample
    change ((scalarVector e programs).pairMaps
      ((scalarQuery s .epsGradSup).pairMaps (slackQuery s))).eval env = _
    rw [pairMaps_eval, pairMaps_eval, read,
      scalarQuery_eval s w .epsGradSup seed ε σ y d ι]
    rfl
  · intro j
    exact packedGradientBound_sound W.chart (t.eps j).weight raw 1 y valid.chart_valid.L0_pos
      (valid.eps_joined j) (valid.eps_flat j)

set_option maxHeartbeats 500000 in
theorem convectionQuery_read (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s))
    (valid : IsWeightValues (decodeWeights s.weights.weights (Reduction.weightData s w)))
    (ef : Fin e → ℝ) (mf : Fin m → ℝ) (es : Fin e → Space → ℝ) (ms : Fin m → Space → ℝ)
    (seed : Tensor (Vec (Parameters s))) (ε σ : ℝ) (y d : Space) (ι : Label) :
    let raw := Reduction.weightData s w
    let W := decodeWeights s.weights.weights raw
    let h := (decodeBoundValues s.weights.bounds raw W.chart).bounds
    let ws := W.pieces ef mf es ms
    SumMajorizes ((convectionQuery s).eval (query s w seed ε σ y d ι))
      ![ws.convD (ws.classOf ι) y,ws.shareHat h ι y] 1 ε := by
  intro raw W h ws
  let t := s.weights.weights
  let up := packedShareHat t raw h ι y
  let a : Fin 2 → ℝ := ![ws.convD (ws.classOf ι) y,up]
  refine ⟨a,?_,?_⟩
  · let env := query s w seed ε σ y d ι
    let args := (weightPoint s).pairMaps
      (tensorMap [_w,_ε,_q,_σ,_y,_d,ι] => yieldTensors [ι] : TensorMap (Inputs s) [Flags 2])
    let samples : Fin 2 → TensorMap (Inputs s) [R0] := fun i =>
      args.pipeMaps (Fin.cases (convDMap t) (fun _ => packedShareHatMap t s.weights.bounds) i)
    have args_eq : args.eval env =
        .cons raw (.cons (vector y) (.cons (shareLabelTensor ι) .nil)) := by
      simp only [args,weightPoint,pairMaps_eval,pipeMaps_eval]
      change (((weightInput s).eval (.cons w .nil)).append
        (.cons (vector y) .nil : Tuple Tensor [Vec 3])).append
          (.cons (shareLabelTensor ι) .nil : Tuple Tensor [Flags 2]) = _
      rw [weightInput_eval]
      rfl
    have sample (i : Fin 2) : (samples i).eval env = .cons (fun _ => a i) .nil := by
      simp only [samples,pipeMaps_eval,args_eq]
      fin_cases i
      · exact convDMap_eval t raw y ι
      · exact packedShareHatMap_eval t s.weights.bounds raw y ι valid.chart_valid.L0_pos
    let limit : TensorMap (Inputs s) [R0] := tensorMap [_w,_ε,_q,_σ,_y,_d,_ι] =>
      letTensor one : R0 := ∑ᵀ over [] => 1;
      yieldTensors [one]
    change ((scalarVector 2 samples).pairMaps (limit.pairMaps (slackQuery s))).eval env = _
    have read := scalarVector_eval 2 samples env a sample
    rw [pairMaps_eval, pairMaps_eval, read]
    rfl
  · intro i
    fin_cases i
    · exact le_rfl
    · exact packedShareHat_sound t raw valid h ef mf es ms ι y

end
end AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
