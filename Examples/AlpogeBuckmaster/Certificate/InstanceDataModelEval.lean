import Certificate.InstanceDataModelEvalPoint
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.InstanceModel
open NumericalCertificates RealNode ComplexNode CellPolynomials
open private refCoord from Certificate.CellPolynomials

abbrev Label := ℤ × ℤ

def reflectLabel (ι : Label) : Label := (-ι.1, ι.2-ι.1)

def evaluationLabels (s : Layout n) (K : Fin n) (f : Field) : List Label :=
  ((s.blocks.filter (fun b => decide (b.cell=K ∧ b.field=f))).flatMap
    (fun b => [b.label,-b.label,reflectLabel b.label,-reflectLabel b.label])).dedup

private def evalBlock (s : Layout n) (K : Fin n) (f : Field) (ι : Label) : Option (Fin s.blocks.length) :=
  (List.finRange s.blocks.length).find? (fun j => decide ((s.blocks.get j).represents K f ι))

private abbrev PolyTable (c d : ℕ) : TensorTy := ⟨.complex,[c,d+1,d+1]⟩

private def orientCoeff (label ι : Label) (raw : Expr V .complex) : Expr V .complex :=
  if label = 0 then Expr.toComplex raw.re else
    if ι = label then raw else Expr.pair raw.re (-raw.im)

private def evalCoefficients (N c d offset : ℕ) (label ι : Label) :
    TensorMap [CVec N] [PolyTable c d] :=
  tensorMap [w] =>
    letTensor coef : PolyTable c d := ∑ᵀ (a,p,q) over [w[j] as raw] =>
      let side := Expr.integer (d+1)
      δ[j,.integer offset+(a*side+p)*side+q] * orientCoeff label ι raw;
    yieldTensors [coef]

private def evaluateComponents (c d : ℕ) :
    TensorMap [PolyTable c d,R0,R0,R0,R0,R0,R0] [CVec c] :=
  tensorMap [coef,lo,hi,bot,top,r,z] =>
    letTensor u : R0 := ∑ᵀ over [r,lo,hi] => refCoord r lo hi;
    letTensor v : R0 := ∑ᵀ over [z,bot,top] => refCoord z bot top;
    letTensor values : CVec c := ∑ᵀ (a) over [coef[a,p,q] as z,u,v] =>
      z * Expr.toComplex (u^(NatExpr.ofInt p)) * Expr.toComplex (v^(NatExpr.ofInt q));
    yieldTensors [values]

/-- One signed mode in the local cylindrical frame. It reads precisely the
coefficient rectangle selected by the model decoder, or zero if absent. -/
def localPoly (s : Layout n) (K : Fin n) (f : Field) (ι : Label) :
    TensorMap (EvalPrepared s) [CVec f.components] :=
  match evalBlock s K f ι with
  | none =>
    tensorMap [_w,_lo,_hi,_bot,_top,_r,_z,_up,_unit,_σ] =>
      letTensor out : CVec f.components := ∑ᵀ (a) over [] => 0;
      yieldTensors [out]
  | some i =>
    let b := s.blocks.get i
    let offset := 1+9*n+((s.blocks.take i.val).map Block.width).sum
    let data : TensorMap (EvalPrepared s) [Data s] :=
      tensorMap [w,_lo,_hi,_bot,_top,_r,_z,_up,_unit,_σ] => yieldTensors [w]
    let coords : TensorMap (EvalPrepared s) [R0,R0,R0,R0,R0,R0] :=
      tensorMap [_w,lo,hi,bot,top,r,z,_up,_unit,_σ] => yieldTensors [lo,hi,bot,top,r,z]
    ((data.pipeMaps (evalCoefficients (Data s).shape.head! f.components b.degree offset b.label ι)).pairMaps coords)
      |>.pipeMaps (evaluateComponents f.components b.degree)

private def reflectedSign (f : Field) (i : Expr V .int) : Expr V .real :=
  let sign (j : Expr V .int) : Expr V .real := 2*δ[j,0]-1
  match f with
  | .velocity | .vorticity => sign i
  | .strain | .vorticityGrad => sign (i/3)*sign (i%3)

private def mixWave (f : Field) : TensorMap [CVec f.components,CVec f.components,C0,R0] [Vec f.components] :=
  tensorMap [up,down,phase,upper] =>
    letTensor value : Vec f.components := ∑ᵀ (a) over [up[a] as u,down[a] as d,phase,upper] =>
      (phase*(Expr.toComplex upper*u + Expr.toComplex ((1-upper)*reflectedSign f a)*d)).re;
    yieldTensors [value]

def waveValue (s : Layout n) (K : Fin n) (f : Field) (m : ℕ) (ι : Label) :
    TensorMap (EvalPrepared s) [Vec f.components] :=
  let phaseIn : TensorMap (EvalPrepared s) [C0,R0] :=
    tensorMap [_w,_lo,_hi,_bot,_top,_r,_z,_up,unit,σ] => yieldTensors [unit,σ]
  let upper : TensorMap (EvalPrepared s) [R0] :=
    tensorMap [_w,_lo,_hi,_bot,_top,_r,_z,up,_unit,_σ] => yieldTensors [up]
  ((localPoly s K f ι).pairMaps (localPoly s K f (reflectLabel ι))).pairMaps
      ((phaseIn.pipeMaps (phaseValue m ι)).pairMaps upper) |>.pipeMaps (mixWave f)

private def addWave (c : ℕ) : TensorMap [Vec c,Vec c] [Vec c] :=
  tensorMap [a,b] =>
    letTensor value : Vec c := ∑ᵀ (i) over [a[i] as a,b[i] as b] => a+b;
    yieldTensors [value]

def sumWaves (s : Layout n) (K : Fin n) (f : Field) (m : ℕ) :
    List Label → TensorMap (EvalPrepared s) [Vec f.components]
  | [] =>
    tensorMap [_w,_lo,_hi,_bot,_top,_r,_z,_up,_unit,_σ] =>
      letTensor out : Vec f.components := ∑ᵀ (a) over [] => 0;
      yieldTensors [out]
  | ι :: rest => ((waveValue s K f m ι).pairMaps (sumWaves s K f m rest)).pipeMaps (addWave f.components)

private def frameEntry (u : Expr V .complex) (i j : Expr V .int) : Expr V .real :=
  δ[i,0]*(δ[j,0]*u.re-δ[j,1]*u.im) +
  δ[i,1]*(δ[j,0]*u.im+δ[j,1]*u.re) + δ[i,2]*δ[j,2]

private def rotateVec : TensorMap [Vec 3,C0] [Vec 3] :=
  tensorMap [v,u] =>
    letTensor value : Vec 3 := ∑ᵀ (i) over [v[j] as v,u] => v * frameEntry u i j;
    yieldTensors [value]

private def rotateMat : TensorMap [Vec 9,C0] [Mat 3 3] :=
  tensorMap [v,u] =>
    letTensor value : Mat 3 3 := ∑ᵀ (i,j) over [v[k] as v,u] =>
      v*frameEntry u i (k/3)*frameEntry u j (k%3);
    yieldTensors [value]

private def frameArg (s : Layout n) : TensorMap (EvalPrepared s) [C0] :=
  tensorMap [_w,_lo,_hi,_bot,_top,_r,_z,_up,unit,_σ] => yieldTensors [unit]

private def modeComponent (s : Layout n) (K : Fin n) (f : Field) (m : ℕ) :
    TensorMap (EvalPrepared s) [Vec f.components,C0] :=
  (sumWaves s K f m (evaluationLabels s K f)).pairMaps (frameArg s)

/-- Velocity, vorticity, strain and vorticity-gradient contribution of the
selected cell, reconstructed in Cartesian coordinates. -/
def cellEvaluate (s : Layout n) (K : Fin n) (m : ℕ) :
    TensorMap (EvalInputs s) [Vec 3,Vec 3,Mat 3 3,Mat 3 3] :=
  (prepareEval s K).pipeMaps <|
    (((modeComponent s K .velocity m).pipeMaps rotateVec).pairMaps
      ((modeComponent s K .vorticity m).pipeMaps rotateVec)).pairMaps
    (((modeComponent s K .strain m).pipeMaps rotateMat).pairMaps
      ((modeComponent s K .vorticityGrad m).pipeMaps rotateMat))

end AlpogeBuckmaster.Translation.InstanceModel
