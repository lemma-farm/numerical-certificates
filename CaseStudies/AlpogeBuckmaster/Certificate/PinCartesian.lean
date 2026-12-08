import Certificate.PotentialEntries
import Certificate.PotentialCylEval
import Certificate.InstanceDataModelEval

namespace AlpogeBuckmaster.Translation.PinCartesian

open NumericalCertificates RealNode PotentialEvaluation
open private rotateMat addWave from Certificate.InstanceDataModelEval
noncomputable section

abbrev BoxQuery (P : TensorTy) := [P,R0,R0,R0,R0,R0,R0,C0,R0]

def prepareCell (s : PotentialEntry.Layout P n k) (K : Fin n) :
    TensorMap (Prepared P) (BoxQuery P) :=
  let data : TensorMap (Prepared P) [P] := tensorMap [w,_r,_z,_u,_σ] => yieldTensors [w]
  let walls := data.pipeMaps s.walls
  let box : TensorMap [CellMesh.Data n] [R0,R0,R0,R0] := tensorMap [w] =>
    letTensor r₁ : R0 := CellRows.endpoint w (CellMesh.wall K 0);
    letTensor r₂ : R0 := CellRows.endpoint w (CellMesh.wall K 1);
    letTensor z₁ : R0 := CellRows.endpoint w (CellMesh.wall K 2);
    letTensor z₂ : R0 := CellRows.endpoint w (CellMesh.wall K 3);
    yieldTensors [r₁,r₂,z₁,z₂]
  let point : TensorMap (Prepared P) [R0,R0,C0,R0] :=
    tensorMap [_w,r,z,u,σ] => yieldTensors [r,z,u,σ]
  (data.pairMaps (walls.pipeMaps box)).pairMaps point

def nonnegative (x : Expr V .real) : Expr V .real :=
  1 - (|x| - x) / (2 * |x|)

def solidGate : TensorMap [R0,R0,R0,R0,R0,R0] [R0] :=
  tensorMap [lo,hi,bot,top,r,z] =>
    letTensor out : R0 := ∑ᵀ over [lo,hi,bot,top,r,z] =>
      nonnegative (r-lo) * nonnegative (hi-r) * nonnegative (|z|-bot) * nonnegative (top-|z|);
    yieldTensors [out]

def evaluateMode (s : PotentialEntry.PinCellLayout P n) (K : Fin n) (l : CellMesh.Key) (a b : Fin 3) :
    TensorMap (BoxQuery P) [C0] :=
  if h : l ∈ s.coefficientLabels K then
    let p := s.polynomial K ⟨l,h⟩ a b
    let data : TensorMap (BoxQuery P) [P] :=
      tensorMap [w,_lo,_hi,_bot,_top,_r,_z,_u,_σ] => yieldTensors [w]
    let coord : TensorMap (BoxQuery P) [R0,R0,R0,R0,R0,R0] :=
      tensorMap [_w,lo,hi,bot,top,r,z,_u,_σ] =>
        letTensor az : R0 := ∑ᵀ over [z] => |z|;
        yieldTensors [lo,hi,bot,top,r,az]
    ((data.pipeMaps p.data).pairMaps coord).pipeMaps (CellPolynomials.evaluate p.degree)
  else
    .bind (t := C0) (∑ᵀ over [] => 0) (.ret (.cons .here .nil))

def reflectMix (sign : Int) : TensorMap [C0,C0,C0,R0] [R0] :=
  tensorMap [pos,neg,phase,z] =>
    letTensor out : R0 := ∑ᵀ over [pos,neg,phase,z] =>
      (phase * (Expr.toComplex (nonnegative z) * pos +
        Expr.toComplex (Expr.toReal (.integer sign)*(1-nonnegative z)) * neg)).re;
    yieldTensors [out]

def modeEntry (s : PotentialEntry.PinCellLayout P n) (K : Fin n) (m : ℕ)
    (l : CellMesh.Key) (a b : Fin 3) : TensorMap (BoxQuery P) [R0] :=
  let phase : TensorMap (BoxQuery P) [C0,R0] :=
    tensorMap [_w,_lo,_hi,_bot,_top,_r,_z,u,σ] => yieldTensors [u,σ]
  let height : TensorMap (BoxQuery P) [R0] :=
    tensorMap [_w,_lo,_hi,_bot,_top,_r,z,_u,_σ] => yieldTensors [z]
  (((evaluateMode s K l a b).pairMaps (evaluateMode s K (-l.1,l.2-l.1) a b)).pairMaps
    ((phase.pipeMaps (character (2*l.2-l.1) (l.1*m))).pairMaps height)).pipeMaps
      (reflectMix ((if a=0 then 1 else -1)*(if b=0 then 1 else -1)))

def scaleAt (i : Fin p) : TensorMap [R0] [Vec p] :=
  tensorMap [x] =>
    letTensor v : Vec p := ∑ᵀ (j) over [x] => δ[j,.integer i.val]*x;
    yieldTensors [v]

def sumVectorMaps (f : α → TensorMap Γ [Vec p]) : List α → TensorMap Γ [Vec p]
  | [] => .bind (t := Vec p) (∑ᵀ (i) over [] => 0) (.ret (.cons .here .nil))
  | a::rest => ((f a).pairMaps (sumVectorMaps f rest)).pipeMaps (addWave p)

def modeVector (s : PotentialEntry.PinCellLayout P n) (K : Fin n) (m : ℕ) :
    TensorMap (BoxQuery P) [Vec 9] :=
  sumVectorMaps (fun l =>
    sumVectorMaps (fun j : Fin 9 =>
      let ab := (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9).symm j
      (modeEntry s K m l ab.1 ab.2).pipeMaps (scaleAt j)) (List.finRange 9))
    (s.labels K).toList

def maskMatrix : TensorMap [Mat 3 3,R0] [Mat 3 3] :=
  tensorMap [A,g] =>
    letTensor out : Mat 3 3 := ∑ᵀ (i,j) over [A[i,j] as x,g] => g*x;
    yieldTensors [out]

def cellMatrix (s : PotentialEntry.Layout P n k) (j : Fin k) (K : Fin n) (m : ℕ) :
    TensorMap (Prepared P) [Mat 3 3] :=
  let phase : TensorMap (BoxQuery P) [C0] :=
    tensorMap [_w,_lo,_hi,_bot,_top,_r,_z,u,_σ] => yieldTensors [u]
  let edges : TensorMap (BoxQuery P) [R0,R0,R0,R0,R0,R0] :=
    tensorMap [_w,lo,hi,bot,top,r,z,_u,_σ] => yieldTensors [lo,hi,bot,top,r,z]
  (prepareCell s K).pipeMaps (
    ((((modeVector (s.pinCells j) K m).pairMaps phase).pipeMaps rotateMat).pairMaps
      (edges.pipeMaps solidGate)).pipeMaps maskMatrix)

def addMatrices : TensorMap [Mat 3 3,Mat 3 3] [Mat 3 3] :=
  tensorMap [A,B] =>
    letTensor out : Mat 3 3 := ∑ᵀ (i,j) over [A[i,j] as a,B[i,j] as b] => a+b;
    yieldTensors [out]

def sumMatrices (f : α → TensorMap Γ [Mat 3 3]) : List α → TensorMap Γ [Mat 3 3]
  | [] => .bind (t := Mat 3 3) (∑ᵀ (i,j) over [] => 0) (.ret (.cons .here .nil))
  | a::rest => ((f a).pairMaps (sumMatrices f rest)).pipeMaps addMatrices

/-- Sum every closed solid that contains the physical point, including
multiple incident cells at shared walls. -/
def matrix (s : PotentialEntry.Layout P n k) (j : Fin k) (m : ℕ) :
    TensorMap (Query P) [Mat 3 3] :=
  (prepare P).pipeMaps (sumMatrices (fun K => cellMatrix s j K m) (List.finRange n))

end
end AlpogeBuckmaster.Translation.PinCartesian
