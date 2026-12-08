import Certificate.WeightEnclosureScalarEvaluation

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode

private def pairFlag (a b : Expr V .int) (l : Label) : Expr V .real :=
  δ[a,.integer l.1] * δ[b,.integer l.2]

private def representativeFlag (a b : Expr V .int) (l : Label) : Expr V .real :=
  if labelRepresentative l = l then
    let same := pairFlag a b l
    same + (1-same)*pairFlag (-a) (-b) l
  else 0

private def tableMatch (l : Label) : TensorMap [Flags 2] [R0] :=
  tensorMap [label] =>
    letTensor hit : R0 := ∑ᵀ over [label[i] as a,label[j] as b] =>
      δ[i,0]*δ[j,1]*representativeFlag a b l;
    yieldTensors [hit]

private def selectScalar : TensorMap [R0,R0,R0] [R0] :=
  tensorMap [flag,a,b] =>
    letTensor value : R0 := ∑ᵀ over [flag,a,b] => flag*a + (1-flag)*b;
    yieldTensors [value]

private def selectClassRows (label : TensorMap Γ [Flags 2]) (branches : Fin c → TensorMap Γ [R0])
    (fallback : Fin c) : List (Label × Fin c) → TensorMap Γ [R0]
  | [] => branches fallback
  | (l,i)::rest =>
    ((label.pipeMaps (tableMatch l)).pairMaps
      ((branches i).pairMaps (selectClassRows label branches fallback rest))).pipeMaps selectScalar

/-- Read a table by first matching the canonical representative of the query label. -/
def classTableMap (s : Layout width c e m) (label : TensorMap Γ [Flags 2])
    (branches : Fin c → TensorMap Γ [R0]) : TensorMap Γ [R0] :=
  selectClassRows label branches s.defaultClass s.classTable

private def classLabel : TensorMap [CVec width,Vec 3,Flags 2] [Flags 2] :=
  tensorMap [_w,_y,label] => yieldTensors [label]

private def classPoint : TensorMap [CVec width,Vec 3,Flags 2] [CVec width,Vec 3] :=
  tensorMap [w,y,_label] => yieldTensors [w,y]

def selectClassMap (s : Layout width c e m)
    (branches : Fin c → TensorMap [CVec width,Vec 3] [R0]) :
    TensorMap [CVec width,Vec 3,Flags 2] [R0] :=
  classTableMap s classLabel (fun i => classPoint.pipeMaps (branches i))

def convDMap (s : Layout width c e m) : TensorMap [CVec width,Vec 3,Flags 2] [R0] :=
  selectClassMap s (fun i => chartScalarInput s.length (s.strain i) 0)

end AlpogeBuckmaster.Translation.WeightEnclosure
