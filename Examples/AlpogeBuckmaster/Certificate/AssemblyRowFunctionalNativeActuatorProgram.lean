import Certificate.PairSurrogateNativeColumns
import Certificate.InstanceDataModelEval
import Certificate.WeightEnclosureNorms
import Certificate.TreeGaugeKernel

namespace AlpogeBuckmaster.Translation.AssemblyRows.NativeProgram
open NumericalCertificates RealNode ComplexNode CellPolynomials
open InstanceModel

abbrev Tests := [R0,R0,R0,R0,R0]

def base (P : TensorTy) : TensorMap (P :: Tests) [P] :=
  tensorMap [w,_u,_v,_σ,_θ,_ε] => yieldTensors [w]

def slack (P : TensorTy) : TensorMap (P :: Tests) [R0] :=
  tensorMap [_w,_u,_v,_σ,_θ,ε] => yieldTensors [ε]

def point (walls : TensorMap [P] [Vec 4]) : TensorMap (P :: Tests) [R0,R0] :=
  let take : TensorMap (P :: Tests) [P,R0,R0] :=
    tensorMap [w,u,v,_σ,_θ,_ε] => yieldTensors [w,u,v]
  (take.pipeMaps (CellLeafQuery.query walls)).pipeMaps
    (tensorMap [r,z,_rHat] => yieldTensors [r,z])

def endpoints : TensorMap [Vec 4] [R0,R0,R0,R0] :=
  ((PairSurrogate.Native.vectorEntry 4 0).pairMaps (PairSurrogate.Native.vectorEntry 4 1)).pairMaps
    ((PairSurrogate.Native.vectorEntry 4 2).pairMaps (PairSurrogate.Native.vectorEntry 4 3))

def geometry (walls : TensorMap [P] [Vec 4]) : TensorMap (P :: Tests) [R0,R0,R0,R0,R0,R0] :=
  (((base P).pipeMaps walls).pipeMaps endpoints).pairMaps (point walls)

def phases (P : TensorTy) : TensorMap (P :: Tests) [C0,R0] :=
  tensorMap [_w,_u,_v,σ,θ,_ε] =>
    letTensor unit : C0 := ∑ᵀ over [θ] => Expr.pair (Expr.cos θ) (Expr.sin θ);
    yieldTensors [unit,σ]

def upper (P : TensorTy) : TensorMap (P :: Tests) [R0] :=
  tensorMap [_w,_u,_v,_σ,_θ,_ε] =>
    letTensor one : R0 := ∑ᵀ over [] => 1;
    yieldTensors [one]

def modelArgs (s : Layout n) (data : TensorMap [P] [Data s]) (walls : TensorMap [P] [Vec 4]) :
    TensorMap (P :: Tests) (EvalPrepared s) :=
  (((base P).pipeMaps data).pairMaps (geometry walls)).pairMaps ((upper P).pairMaps (phases P))

/-- The model evaluator uses the same signed polynomial block selector as the decoder. -/
def modelSample (s : Layout n) (data : TensorMap [P] [Data s]) (walls : TensorMap [P] [Vec 4])
    (K : Fin n) (f : Field) (ι : Label) : TensorMap (P :: Tests) [CVec f.components] :=
  (modelArgs s data walls).pipeMaps (localPoly s K f ι)

def exactArgs (field : TensorMap [P] [Q]) (walls : TensorMap [P] [Vec 4]) :
    TensorMap (P :: Tests) [Q,R0,Vec 3] :=
  ((base P).pipeMaps field).pairMaps ((point walls).pipeMaps PairSurrogate.Native.position)

def subtract : TensorMap [CVec 3,CVec 3] [CVec 3] :=
  tensorMap [a,b] =>
    letTensor out : CVec 3 := ∑ᵀ (j) over [a[j] as x,b[j] as y] => x-y;
    yieldTensors [out]

def difference (exact : TensorMap (P :: Tests) [CVec 3]) (model : TensorMap (P :: Tests) [CVec 3]) :
    TensorMap (P :: Tests) [CVec 3] :=
  (exact.pairMaps model).pipeMaps subtract

def envelopeValue (walls : TensorMap [P] [Vec 4]) (coef : TensorMap [P] [CMat (d+1) (d+1)]) :
    TensorMap (P :: Tests) [C0] :=
  (((base P).pipeMaps coef).pairMaps (geometry walls)).pipeMaps (CellPolynomials.evaluate d)

def absolute : TensorMap [C0] [R0] :=
  tensorMap [value] =>
    letTensor norm : R0 := ∑ᵀ over [value] => |value|;
    yieldTensors [norm]

def pointCheck (diff : TensorMap (P :: Tests) [CVec 3]) (walls : TensorMap [P] [Vec 4])
    (envelope : TensorMap [P] [CMat (d+1) (d+1)]) : Region P Tests :=
  WeightEnclosure.amplitudeCheck 3 (diff.pairMaps
    (((envelopeValue walls envelope).pipeMaps absolute).pairMaps (slack P)))

def asRow : TensorMap [CVec 3] [CMat 1 3] :=
  tensorMap [v] =>
    letTensor row : CMat 1 3 := ∑ᵀ (i,j) over [v[j]] => v;
    yieldTensors [row]

def offCheck (diff : TensorMap (P :: Tests) [CVec 3]) : Region P Tests :=
  ⟨[[1,3]], ((diff.pipeMaps asRow).pairMaps (slack P)).pipeMaps (TreeGauge.zeroEntries 1 3)⟩

def add : TensorMap [CVec 3,CVec 3] [CVec 3] :=
  tensorMap [a,b] =>
    letTensor out : CVec 3 := ∑ᵀ (j) over [a[j] as x,b[j] as y] => x+y;
    yieldTensors [out]

def scale : TensorMap [CVec 3,C0] [CVec 3] :=
  tensorMap [v,phase] =>
    letTensor out : CVec 3 := ∑ᵀ (j) over [v[j],phase] => phase*v;
    yieldTensors [out]

def groupWave (m : ℕ) (ι : Label) (sample : TensorMap (P :: Tests) [CVec 3]) :
    TensorMap (P :: Tests) [CVec 3] :=
  (sample.pairMaps ((phases P).pipeMaps (phaseValue m ι))).pipeMaps scale

def groupSum (terms : List (TensorMap (P :: Tests) [CVec 3])) : TensorMap (P :: Tests) [CVec 3] :=
  terms.foldr (fun wave rest => (wave.pairMaps rest).pipeMaps add)
    (tensorMap [_w,_u,_v,_σ,_θ,_ε] =>
      letTensor zero : CVec 3 := ∑ᵀ (j) over [] => 0;
      yieldTensors [zero])

def absCap : TensorMap [R0] [R0] :=
  tensorMap [cap] =>
    letTensor out : R0 := ∑ᵀ over [cap] => |cap|;
    yieldTensors [out]

def groupCheck (terms : List (TensorMap (P :: Tests) [CVec 3])) (cap : TensorMap [P] [R0]) :
    Region P Tests :=
  WeightEnclosure.amplitudeCheck 3
    ((groupSum terms).pairMaps ((((base P).pipeMaps cap).pipeMaps absCap).pairMaps (slack P)))

/-- Axes and regions are fixed before passing data, phase queries and slack. -/
def certificate (regions : List (Region P Tests)) : Certificate P Tests where
  premise := ⟨[[]], slack P⟩
  conclusion := regions.foldr Region.inter ⟨[], .ret .nil⟩

end AlpogeBuckmaster.Translation.AssemblyRows.NativeProgram
