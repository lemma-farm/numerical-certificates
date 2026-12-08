import Certificate.DefectRowsNormalized
import Certificate.OffsetEnclosurePairs

namespace AlpogeBuckmaster.Translation.DefectRowsPacked
open NumericalCertificates RealNode
open private ballProjection from Certificate.OffsetEnclosurePairs

abbrev width (rows terms : ℕ) := rows * rows + rows * (terms + 2)
abbrev Block (rows terms : ℕ) := Vec (width rows terms)
abbrev QueryTests (k rows terms : ℕ) := [Block rows terms, R0, Vec rows, Vec k, R0, Vec 3]
abbrev Query (P : TensorTy) (k rows terms : ℕ) := P :: QueryTests k rows terms

def inverse (rows terms : ℕ) : TensorMap [Block rows terms] [Mat rows rows] :=
  tensorMap [w] =>
    letTensor a : Mat rows rows := ∑ᵀ (i,j) over [w[u]] =>
      δ[u,.integer rows * i + j] * w;
    yieldTensors [a]

def rowOffset (terms : ℕ) (a : Fin rows) : ℕ := rows * rows + a.val * (terms + 2)

def capTable (rows terms : ℕ) : TensorMap [Block rows terms] [Vec rows] :=
  tensorMap [w] =>
    letTensor a : Vec rows := ∑ᵀ (i) over [w[u]] =>
      δ[u,.integer (rows * rows) + i * .integer (terms + 2)] * w;
    yieldTensors [a]

def rowTable (terms : ℕ) (a : Fin rows) :
    TensorMap [Block rows terms] [CellIntegral.Coeff terms, R0, R0] :=
  tensorMap [w] =>
    letTensor c : CellIntegral.Coeff terms := ShiftEnclosure.slice w (rowOffset terms a + 2);
    letTensor error : R0 := ShiftEnclosure.readAt w (rowOffset terms a + 1);
    letTensor cap : R0 := ShiftEnclosure.readAt w (rowOffset terms a);
    yieldTensors [c,error,cap]

/-- All physical inputs come from the parent certificate's original tables. -/
structure Layout (P : TensorTy) (k rows : ℕ) where
  gram : TensorMap [P] [Mat rows rows]
  radius : TensorMap [P] [R0]
  scale : TensorMap [P] [R0]
  bound : TensorMap [P] [R0]
  defect : TensorMap [P, Vec k, R0, Vec 3] [Vec 3]
  generator : Fin rows → TensorMap [P, R0, Vec 3] [Vec 3]

private def head : TensorMap (Query P k rows terms) [P] := .ret (.cons .here .nil)
private def suffix : TensorMap (Query P k rows terms) [Block rows terms] :=
  .ret (.cons (.next .here) .nil)
private def slack : TensorMap (Query P k rows terms) [R0] :=
  .ret (.cons (.next (.next .here)) .nil)
private def time : TensorMap (Query P k rows terms) [R0] :=
  tensorMap [_w,_b,_ε,_x,_q,t,_y] => yieldTensors [t]

def positiveArgs (L : Layout P k rows) (terms : ℕ) :
    TensorMap (Query P k rows terms) [Mat rows rows, Vec rows, R0] :=
  (head.pipeMaps L.gram).pairMaps (tensorMap [_w,_b,ε,x,_q,_t,_y] => yieldTensors [x,ε])

def inverseArgs (L : Layout P k rows) (terms : ℕ) :
    TensorMap (Query P k rows terms) [Mat rows rows, Mat rows rows, R0] :=
  ((head.pipeMaps L.gram).pairMaps (suffix.pipeMaps (inverse rows terms))).pairMaps slack

def budgetArgs (L : Layout P k rows) (terms : ℕ) :
    TensorMap (Query P k rows terms) [Mat rows rows, Vec rows, R0, R0, R0] :=
  let data := (suffix.pipeMaps (inverse rows terms)).pairMaps (suffix.pipeMaps (capTable rows terms))
  ((data.pairMaps ((head.pipeMaps L.scale).pairMaps (head.pipeMaps L.bound))).pairMaps slack)

def projectBall (L : Layout P k rows) (terms : ℕ) :
    TensorMap (Query P k rows terms) (Query P k rows terms) :=
  let x : TensorMap (Query P k rows terms) [Vec 3] :=
    tensorMap [_w,_b,_ε,_x,_q,_t,y] => yieldTensors [y]
  let keep : TensorMap (Query P k rows terms) [P,Block rows terms,R0,Vec rows,Vec k,R0] :=
    tensorMap [w,b,ε,x,q,t,_y] => yieldTensors [w,b,ε,x,q,t]
  keep.pairMaps (((head.pipeMaps L.radius).pairMaps x).pipeMaps ballProjection)

def pointArgs (L : Layout P k rows) (terms : ℕ) (a : Fin rows) :
    TensorMap (Query P k rows terms) [Vec 3,Vec 3,R0,R0,R0] :=
  let defect : TensorMap (Query P k rows terms) [P,Vec k,R0,Vec 3] :=
    tensorMap [w,_b,_ε,_x,q,t,y] => yieldTensors [w,q,t,y]
  let generator : TensorMap (Query P k rows terms) [P,R0,Vec 3] :=
    tensorMap [w,_b,_ε,_x,_q,t,y] => yieldTensors [w,t,y]
  let entry := suffix.pipeMaps (rowTable terms a)
  let coeff : TensorMap [CellIntegral.Coeff terms,R0,R0,R0] [CellIntegral.Coeff terms,R0] :=
    tensorMap [c,_error,_cap,t] => yieldTensors [c,t]
  let model := (entry.pairMaps time).pipeMaps (coeff.pipeMaps (CellIntegral.value terms))
  let err := entry.pipeMaps (tensorMap [_c,error,_cap] => yieldTensors [error])
  ((defect.pipeMaps L.defect).pairMaps (generator.pipeMaps (L.generator a))).pairMaps
    ((model.pairMaps err).pairMaps slack)

def costArgs (L : Layout P k rows) (terms : ℕ) (a : Fin rows) :
    TensorMap (Query P k rows terms) [R0,R0,R0,R0,R0,R0] :=
  let entry := suffix.pipeMaps (rowTable terms a)
  let coeff : TensorMap [CellIntegral.Coeff terms,R0,R0] [CellIntegral.Coeff terms] :=
    tensorMap [c,_error,_cap] => yieldTensors [c]
  let moment := entry.pipeMaps (coeff.pipeMaps (CellIntegral.moment terms))
  ((((head.pipeMaps L.radius).pairMaps moment).pairMaps entry).pairMaps slack).pipeMaps
    (tensorMap [r,m,_c,e,b,ε] =>
      letTensor zero : R0 := ∑ᵀ over [] => 0;
      yieldTensors [r,m,zero,e,b,ε])

def pointCheck (L : Layout P k rows) (terms : ℕ) (a : Fin rows) : Region P (QueryTests k rows terms) :=
  ⟨[[]], (projectBall L terms).pipeMaps ((pointArgs L terms a).pipeMaps OffsetEnclosure.pairResidual)⟩

def costCheck (L : Layout P k rows) (terms : ℕ) (a : Fin rows) : Region P (QueryTests k rows terms) :=
  ⟨[[]], (costArgs L terms a).pipeMaps OffsetEnclosure.pairBudget⟩

def rowChecks (L : Layout P k rows) (terms : ℕ) (a : Fin rows) : Region P (QueryTests k rows terms) :=
  (pointCheck L terms a).inter (costCheck L terms a)

def positiveCheck (L : Layout P k rows) (terms : ℕ) : Region P (QueryTests k rows terms) :=
  ⟨[[rows,rows],[]], (positiveArgs L terms).pipeMaps (CreditPatch.testFormResiduals rows)⟩

def inverseCheck (L : Layout P k rows) (terms : ℕ) : Region P (QueryTests k rows terms) :=
  ⟨[[]], (inverseArgs L terms).pipeMaps (CreditPatch.inverseResiduals rows)⟩

def budgetCheck (L : Layout P k rows) (terms : ℕ) : Region P (QueryTests k rows terms) :=
  ⟨[[],[]], (budgetArgs L terms).pipeMaps (DefectRows.normalizedBudget rows)⟩

def allRows (L : Layout P k rows) (terms : ℕ) : Region P (QueryTests k rows terms) :=
  ((List.finRange rows).map (rowChecks L terms)).foldr Region.inter ⟨[],.ret .nil⟩

def checks (L : Layout P k rows) (terms : ℕ) : Region P (QueryTests k rows terms) :=
  (positiveCheck L terms).inter ((inverseCheck L terms).inter
    ((budgetCheck L terms).inter (allRows L terms)))

end AlpogeBuckmaster.Translation.DefectRowsPacked
