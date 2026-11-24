import Certificate.RowFamily
import Certificate.PinCartesian

namespace AlpogeBuckmaster.Translation.DefectRowsGeneratorProgram
open NumericalCertificates RealNode ComplexNode
open PotentialEvaluation PinCartesian
open private PolyTable evaluateComponents rotateVec from Certificate.InstanceDataModelEval

abbrev Query (s : RowFamily.Layout n) := PotentialEvaluation.Query (RowFamily.Data s)
abbrev BoxQuery (s : RowFamily.Layout n) := PinCartesian.BoxQuery (RowFamily.Data s)

def boxArgs (s : RowFamily.Layout n) (K : Fin n) :
    TensorMap (Prepared (RowFamily.Data s)) (BoxQuery s) :=
  tensorMap [w,r,z,unit,σ] =>
    letTensor r₁ : R0 := CellRows.endpoint w (CellMesh.wall K 0);
    letTensor r₂ : R0 := CellRows.endpoint w (CellMesh.wall K 1);
    letTensor z₁ : R0 := CellRows.endpoint w (CellMesh.wall K 2);
    letTensor z₂ : R0 := CellRows.endpoint w (CellMesh.wall K 3);
    yieldTensors [w,r₁,r₂,z₁,z₂,r,z,unit,σ]

/-- Select one test in the packed representative's coefficient block. -/
def selectTest (t : Fin tests) (d : ℕ) :
    TensorMap [CellRows.Coeff tests d] [PolyTable 3 d] :=
  tensorMap [a] =>
    letTensor coef : PolyTable 3 d := ∑ᵀ (c,p,q) over [a[j,c,p,q] as a] =>
      δ[j,.integer t.val] * a;
    yieldTensors [coef]

def localTest (s : RowFamily.Layout n) (b : RowFamily.Block n) (offset : ℕ) (t : Fin b.tests) :
    TensorMap (BoxQuery s) [CVec 3] :=
  let coeff : TensorMap (BoxQuery s) [CellRows.Coeff b.tests b.degree] :=
    tensorMap [w,_lo,_hi,_bot,_top,_r,_z,_unit,_σ] =>
      letTensor a : CellRows.Coeff b.tests b.degree :=
        CellRows.coefficientsAt b.tests b.degree (offset+1) w;
      yieldTensors [a]
  let point : TensorMap (BoxQuery s) [R0,R0,R0,R0,R0,R0] :=
    tensorMap [_w,lo,hi,bot,top,r,z,_unit,_σ] =>
      letTensor az : R0 := ∑ᵀ over [z] => |z|;
      yieldTensors [lo,hi,bot,top,r,az]
  ((coeff.pipeMaps (selectTest t b.degree)).pairMaps point).pipeMaps (evaluateComponents 3 b.degree)

/-- The height sign selects the reflected harmonic and changes the two frame
signs. The imaginary generator is the real part after multiplication by (-i). -/
def waveParts (realPart : Bool) : TensorMap [CVec 3,C0,C0,R0] [Vec 3] :=
  tensorMap [v,up,down,z] =>
    letTensor out : Vec 3 := ∑ᵀ (c) over [v[c] as a,up,down,z] =>
      let upper := nonnegative z
      let reflection := 2*δ[c,0]-1
      let w := (Expr.toComplex upper * up + Expr.toComplex ((1-upper)*reflection) * down) * a
      if realPart then w.re else w.im;
    yieldTensors [out]

def maskVector : TensorMap [Vec 3,R0] [Vec 3] :=
  tensorMap [v,mask] =>
    letTensor out : Vec 3 := ∑ᵀ (j) over [v[j] as a,mask] => mask * a;
    yieldTensors [out]

def phaseArgs (s : RowFamily.Layout n) : TensorMap (BoxQuery s) [C0,R0] :=
  tensorMap [_w,_lo,_hi,_bot,_top,_r,_z,unit,σ] => yieldTensors [unit,σ]

def rowWave (s : RowFamily.Layout n) (b : RowFamily.Block n) (offset : ℕ) (t : Fin b.tests)
    (realPart : Bool) : TensorMap (BoxQuery s) [Vec 3] :=
  let phase := phaseArgs s
  let up := phase.pipeMaps (InstanceModel.phaseValue s.azimuthOrder b.label)
  let down := phase.pipeMaps (InstanceModel.phaseValue s.azimuthOrder (-b.label.1,b.label.2-b.label.1))
  let height : TensorMap (BoxQuery s) [R0] :=
    tensorMap [_w,_lo,_hi,_bot,_top,_r,z,_unit,_σ] => yieldTensors [z]
  ((localTest s b offset t).pairMaps (up.pairMaps (down.pairMaps height))).pipeMaps (waveParts realPart)

def onCell (s : RowFamily.Layout n) (b : RowFamily.Block n) (offset : ℕ) (t : Fin b.tests)
    (realPart : Bool) : TensorMap (BoxQuery s) [Vec 3] :=
  let phase : TensorMap (BoxQuery s) [C0] :=
    tensorMap [_w,_lo,_hi,_bot,_top,_r,_z,unit,_σ] => yieldTensors [unit]
  let walls : TensorMap (BoxQuery s) [R0,R0,R0,R0,R0,R0] :=
    tensorMap [_w,lo,hi,bot,top,r,z,_unit,_σ] => yieldTensors [lo,hi,bot,top,r,z]
  (((rowWave s b offset t realPart).pairMaps phase).pipeMaps rotateVec).pairMaps
    (walls.pipeMaps solidGate) |>.pipeMaps maskVector

/-- Evaluate the original solid-cell generator, including all closed walls. -/
def evalSelected (s : RowFamily.Layout n) (b : RowFamily.Block n) (offset : ℕ) (t : Fin b.tests)
    (realPart : Bool) : TensorMap (Query s) [Vec 3] :=
  (prepare (RowFamily.Data s)).pipeMaps ((boxArgs s b.cell).pipeMaps (onCell s b offset t realPart))

/-- The program and the paper decoder select the same original real row. -/
def generatorEval (s : RowFamily.Layout n) (a : Fin (Fintype.card (RowFamily.RowIndex s))) :
    TensorMap (Query s) [Vec 3] :=
  let row := RowFamily.row s a
  evalSelected s (RowFamily.block s row.1) (RowFamily.blockOffset s row.1) row.2.1 (row.2.2.val == 0)

/-- Read the row parameters from an enclosing packed candidate at the same query point. -/
def fromRowData (s : RowFamily.Layout n) (source : TensorMap [P] [RowFamily.Data s])
    (a : Fin (Fintype.card (RowFamily.RowIndex s))) : TensorMap (PotentialEvaluation.Query P) [Vec 3] :=
  let data : TensorMap (PotentialEvaluation.Query P) [P] :=
    tensorMap [w,_σ,_y] => yieldTensors [w]
  let point : TensorMap (PotentialEvaluation.Query P) [R0,Vec 3] :=
    tensorMap [_w,σ,y] => yieldTensors [σ,y]
  ((data.pipeMaps source).pairMaps point).pipeMaps (generatorEval s a)

end AlpogeBuckmaster.Translation.DefectRowsGeneratorProgram
