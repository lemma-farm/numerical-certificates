import Certificate.ModeCoverPieceReplay
import Certificate.CoefficientCoverTables
import Certificate.CoefficientEnclosureHarmonics
import Certificate.WeightEnclosureReductionPrograms

namespace AlpogeBuckmaster.Translation.ModeCoverPieceReplay

open NumericalCertificates RealNode ComplexNode InstanceData CoefficientEnclosure
open WeightEnclosure WeightEnclosure.Cumulative

def amplitudeField : Fin 4 → HarmonicLayout width → ChartBoundLayout width
  | 0 => HarmonicLayout.velocity
  | 1 => HarmonicLayout.gradient
  | 2 => HarmonicLayout.vorticity
  | _ => HarmonicLayout.vorticityGradient

private def boundsPoint (project : TensorMap [P] [CVec width]) :
    TensorMap [P,R0,R0] [CVec width,R0,R0] :=
  let head : TensorMap [P,R0,R0] [P] := .ret (.cons .here .nil)
  (head.pipeMaps project).pairMaps (tensorMap [_w,r,z] => yieldTensors [r,z])

def packedBounds (project : TensorMap [P] [CVec width]) (length : Fin width) (a : PieceLayout width e m) :
    Bounds P e m :=
  let plane := boundsPoint project
  { epsFreq := fun i => project.pipeMaps (ExteriorCoverData.readReal (a.epsFreq i))
    muFreq := fun i => project.pipeMaps (ExteriorCoverData.readReal (a.muFreq i))
    epsInward := fun i j => plane.pipeMaps (a.epsInwardMap length i j)
    epsOutward := fun i j => plane.pipeMaps (a.epsOutwardMap length i j)
    muInward := fun i j => plane.pipeMaps (a.muInwardMap length i j)
    muOutward := fun i j => plane.pipeMaps (a.muOutwardMap length i j) }

private def weightOnPoint (s : Reduction.Layout n width c e m)
    (project : TensorMap [P] [Reduction.Data s]) :
    TensorMap [P,Vec (Parameters s),R0,R0] [CVec width,Vec 3] :=
  let parent : TensorMap [P,Vec (Parameters s),R0,R0] [P] := .ret (.cons .here .nil)
  let point : TensorMap [P,Vec (Parameters s),R0,R0] [P,R0,R0] :=
    tensorMap [w,_seed,r,z] => yieldTensors [w,r,z]
  (parent.pipeMaps (project.pipeMaps (weightInput s))).pairMaps
    (point.pipeMaps (FarField.planePointMap P))

def packedAmplitudes (s : Reduction.Layout n width c e m) (project : TensorMap [P] [Reduction.Data s])
    (labels : Fin h → Label) (present : Finset Label) (j : Fin 4) :
    TensorMap [P,Vec (Parameters s),R0,R0] [Vec h] :=
  amplitudeVector fun r =>
    if labels r ∈ present then (weightOnPoint s project).pipeMaps
      (paddedHarmonicMap s.weights.weights.length s.weights.bounds (amplitudeField j) (labels r))
    else .bind (t := R0) (∑ᵀ over [] => 0) (.ret (.cons .here .nil))

private def ignorableInputs (s : Reduction.Layout n width c e m) :
    TensorMap [P,Vec (Parameters s)] (EnclosureTests (Parameters s)) :=
  tensorMap [_w,seed] =>
    letTensor zero : R0 := ∑ᵀ over [] => 0;
    letTensor space : Vec 3 := ∑ᵀ (i) over [] => 0;
    letTensor label : Flags 2 := ∑ᵀ (i) over [] => 0;
    yieldTensors [zero,seed,zero,space,space,label]

def packedSources (s : Reduction.Layout n width c e m) (project : TensorMap [P] [Reduction.Data s])
    (labels : Fin h → Label) (present : Finset Label) : Sources P (Parameters s) e m h :=
  let parent : TensorMap [P,Vec (Parameters s)] [P] := .ret (.cons .here .nil)
  let args := (parent.pipeMaps project).pairMaps (ignorableInputs s)
  { period := args.pipeMaps (periodQuery s)
    epsFrame := fun i => args.pipeMaps (frameQuery s s.weights.epsFrame i)
    muFrame := fun i => args.pipeMaps (frameQuery s s.weights.muFrame i)
    amplitudes := packedAmplitudes s project labels present }

end AlpogeBuckmaster.Translation.ModeCoverPieceReplay
