import Certificate.JetSpline
import Certificate.StepPhase
import Certificate.ScalarCertificate

namespace AlpogeBuckmaster.Translation.ProfileKey
open NumericalCertificates RealNode

abbrev C0 : TensorTy := ⟨.complex,[]⟩
abbrev C3 : TensorTy := ⟨.complex,[3]⟩

/-- Azimuthal order in the reported Appendix B example. -/
abbrev azimuthOrder : ℕ := 19

/-- Geometry for two spline components of one representative at azimuthal order
19. In the axisymmetric branch these are stream and swirl, respectively. -/
structure MeshLayout where
  radialT : JetSpline.Axis
  radialX : JetSpline.Axis
  polarT : JetSpline.Axis
  polarX : JetSpline.Axis
  radialT_order : 1 ≤ radialT.order
  radialX_order : 1 ≤ radialX.order
  polarT_order : 1 ≤ polarT.order
  polarX_order : 1 ≤ polarX.order

structure Layout extends MeshLayout where
  stepCells : Nat
  stepDegree : Nat
  parameters : Nat

structure Key where
  azimuth : Int
  timeLabel : Int
  phaseIndex : Int
  extraLow : Nat
  extraHigh : Nat

private abbrev stepSize (s : Layout) := (StepPhase.Data s.stepCells s.stepDegree).shape.head!
private abbrev radialSize (s : Layout) := (JetSpline.Data s.radialT s.radialX).shape.head!
private abbrev polarSize (s : Layout) := (JetSpline.Data s.polarT s.polarX).shape.head!
private abbrev rates (s : Layout) := stepSize s + 2
private abbrev radial (s : Layout) := rates s + s.parameters
private abbrev polar (s : Layout) := radial s + radialSize s

/-- Step data (including chart length), base-phase amplitude and denominator,
parameter rates, radial jet and polar jet. -/
abbrev Data (s : Layout) := Vec (polar s + polarSize s)
private abbrev Prepared (s : Layout) := [Data s,R0,R0,Vec 3,R0,R0,Vec s.parameters,R0]

private def slice (w : Slot Γ (Vec m)) (offset : Nat) : Step Γ (Vec n) :=
  ∑ᵀ (i) over [w[h] as z] => δ[h, .integer offset+i] * z

private def entry (w : Slot Γ (Vec m)) (i : Nat) : Step Γ R0 :=
  ∑ᵀ over [w[h] as z] => δ[h, .integer i] * z

private def prepare (s : Layout) : TensorMap [Data s,Vec s.parameters,R0,Vec 3] (Prepared s) :=
  tensorMap [w,q,σ,y] =>
    letTensor L : R0 := entry w 0;
    letTensor sq : R0 := ∑ᵀ over [y[i] as z] => z^2;
    letTensor r : R0 := ∑ᵀ over [sq] => Expr.sqrt sq;
    letTensor t : R0 := ∑ᵀ over [r,L] => r/(r+L);
    letTensor x : R0 := ∑ᵀ over [y[i] as z,r] => δ[i, 2]*z/r;
    yieldTensors [w,t,x,y,r,sq,q,σ]

private def jetInputs (s : Layout) (offset width : Nat) :
    TensorMap (Prepared s) [Vec width,R0,R0] :=
  tensorMap [w,t,x,_y,_r,_sq,_q,_σ] =>
    letTensor jet : Vec width := slice w offset;
    yieldTensors [jet,t,x]

private def stepInputs (s : Layout) :
    TensorMap (Prepared s) [StepPhase.Data s.stepCells s.stepDegree,R0] :=
  tensorMap [w,_t,_x,_y,_r,sq,_q,_σ] =>
    letTensor step : StepPhase.Data s.stepCells s.stepDegree := slice w 0;
    yieldTensors [step,sq]

private def cisR (z : Expr V .real) := Expr.pair (Expr.cos z) (Expr.sin z)

/-- The base phase is A log(1+s/B), B>0. Its scaled derivative comes from
the same two parameters. On the axis the normalized plane coordinate is zero. A nonzero azimuth has
zero weighted components there, while azimuth zero has character one. -/
private def basePhase (s : Layout) (key : Key) : TensorMap (Prepared s) [R0,R0,R0,C0] :=
  tensorMap [w,_t,_x,y,_r,sq,q,σ] =>
    letTensor amplitude : R0 := entry w (stepSize s);
    letTensor denominator : R0 := entry w (stepSize s+1);
    letTensor rate : Vec s.parameters := slice w (rates s);
    letTensor drift : R0 := ∑ᵀ over [rate[i] as a,q[i] as b] => a*b;
    letTensor phase : R0 := ∑ᵀ over [amplitude,denominator,sq] =>
      amplitude * Expr.log (1+sq/denominator);
    letTensor slope : R0 := ∑ᵀ over [amplitude,denominator,sq] =>
      2*amplitude*sq/(denominator+sq);
    letTensor plane : C0 := ∑ᵀ over [y[i] as z] => Expr.pair (δ[i, 0]*z) (δ[i, 1]*z);
    letTensor character : C0 := ∑ᵀ over [plane,σ] =>
      let h := |plane|
      let u := Expr.pair (plane.re/h) (plane.im/h)
      let v := if key.azimuth < 0 then Expr.pair u.re (-u.im) else u
      v ^ (azimuthOrder*key.azimuth.natAbs) * cisR (2*Expr.pi*Expr.toReal (.integer (2*key.timeLabel-key.azimuth))*σ);
    yieldTensors [phase,slope,drift,character]

private def moved (key : Key) : TensorMap [R0,R0,R0,R0,R0,C0] [C0,R0] :=
  tensorMap [step,stepSlope,base,baseSlope,drift,character] =>
    letTensor phase : C0 := ∑ᵀ over [step,base,drift,character] =>
      character * cisR (Expr.toReal (.integer key.phaseIndex)*(base+drift*step));
    letTensor slope : R0 := ∑ᵀ over [stepSlope,baseSlope,drift] =>
      Expr.toReal (.integer key.phaseIndex)*(baseSlope+drift*stepSlope);
    yieldTensors [phase,slope]

private def weight (key : Key) (t : Expr V .real) :=
  t^(key.extraLow+2) * (1-t)^(key.extraHigh+1)

private def weightDeriv (key : Key) (t : Expr V .real) :=
  Expr.toReal (.integer (key.extraLow+2))*t^(key.extraLow+1)*(1-t)^(key.extraHigh+1) -
  Expr.toReal (.integer (key.extraHigh+1))*t^(key.extraLow+2)*(1-t)^key.extraHigh

private def polarFactor (v : Expr V .real) : Expr V .real := 1-v^2

private abbrev Parts := [C3,C3,C0,R0,R0,R0,Vec 3,R0]
private abbrev Components := [C0,C0,C0,C0,R0,Vec 3,R0]
private def reduced (key : Key) : TensorMap Parts Components :=
  tensorMap [rad,pol,phase,slope,t,x,y,r] =>
    letTensor ur : C0 := ∑ᵀ over [rad[j] as z,t,x] =>
      z * Expr.toComplex (δ[j, 0] * weight key t * (polarFactor x)^2);
    letTensor up : C0 := ∑ᵀ over [pol[j] as z,t,x] =>
      z * Expr.toComplex (δ[j, 0] * weight key t * (polarFactor x)^2);
    letTensor rt : C0 := ∑ᵀ over [rad[j] as z,t,x] =>
      z * Expr.toComplex (t*(1-t)*(polarFactor x)^2 *
        (δ[j, 0] * weightDeriv key t + δ[j, 1] * weight key t));
    letTensor px : C0 := ∑ᵀ over [pol[j] as z,t,x] =>
      z * Expr.toComplex (weight key t *
        (δ[j, 2] * (polarFactor x)^3 - δ[j, 0] * 6*x*(polarFactor x)^2));
    letTensor az : C0 := ∑ᵀ over [rt,ur,slope,px] =>
      Expr.pair 0 (1 / Expr.toReal (.integer ((azimuthOrder : ℤ)*key.azimuth))) * (rt + Expr.pair 2 slope * ur - px);
    yieldTensors [ur,up,az,phase,x,y,r]

private def cartesian : TensorMap Components [C3] :=
  tensorMap [ur,up,az,phase,x,y,r] =>
    letTensor cart : C3 :=
      ∑ᵀ (i) over [phase,ur,up,az,y[j] as z,x,r] =>
        phase * (ur * Expr.toComplex (δ[i, j]*z/r) +
          up * Expr.toComplex ((1-δ[i, 2])*δ[i, j]*x*z/r -
            δ[i, 2]*δ[j, 0]*(1-x^2)) +
          az * Expr.toComplex ((δ[i, 1]*δ[j, 0] - δ[i, 0]*δ[j, 1])*z/r));
    yieldTensors [cart]

/-- Both jet blocks, the moved key phase and the chart coordinates, computed once. -/
private def parts (s : Layout) (key : Key) : TensorMap [Data s,Vec s.parameters,R0,Vec 3] Parts :=
  let radialJet := pipeMaps (jetInputs s (radial s) (radialSize s))
    (JetSpline.firstJet s.radialT s.radialX s.radialT_order s.radialX_order)
  let polarJet := pipeMaps (jetInputs s (polar s) (polarSize s))
    (JetSpline.firstJet s.polarT s.polarX s.polarT_order s.polarX_order)
  let step := pipeMaps (stepInputs s) (StepPhase.evaluate s.stepCells s.stepDegree)
  let phase := pipeMaps (pairMaps step (basePhase s key)) (moved key)
  let coords : TensorMap (Prepared s) [R0,R0,Vec 3,R0] :=
    tensorMap [_w,t,x,y,r,_sq,_q,_σ] => yieldTensors [t,x,y,r]
  pipeMaps (prepare s) (pairMaps (pairMaps radialJet polarJet) (pairMaps phase coords))

/-- Nonaxisymmetric branch of keyVector at an arbitrary Cartesian point. -/
def evaluate (s : Layout) (key : Key) (_hm : key.azimuth ≠ 0)
    (_hr : 2 ≤ s.radialT.order) (_hp : 2 ≤ s.polarX.order) :
    TensorMap [Data s,Vec s.parameters,R0,Vec 3] [C3] :=
  pipeMaps (parts s key) (pipeMaps (reduced key) cartesian)

private def onBlock {width : Nat} (offset : Nat) (c : Certificate (Vec n) [R0]) :
    Region (Vec width) [R0] :=
  let project : TensorMap [Vec width,R0] [Vec n,R0] := tensorMap [w,ε] =>
    letTensor block : Vec n := slice w offset;
    yieldTensors [block,ε]
  ⟨c.conclusion.shapes, pipeMaps project c.conclusion.residuals⟩

private def both (a b : Region P T) : Region P T :=
  ⟨a.shapes ++ b.shapes, by
    simpa only [List.map_append] using pairMaps a.residuals b.residuals⟩

/-- Conditions used by the evaluator. Each projected subcertificate has the
same positive-slack premise. The conditional symmetry checks for key orbits
belong to the assembly of representatives. -/
private def certificate (s : Layout) : Certificate (Data s) [R0] where
  premise := ⟨[[]], tensorMap [_w,ε] => yieldTensors [ε]⟩
  conclusion :=
    let den : Region (Data s) [R0] := ⟨[[]], tensorMap [w,_ε] =>
      letTensor b : R0 := entry w (stepSize s+1);
      yieldTensors [b]⟩
    both den (both (onBlock 0 (StepPhase.certificate s.stepCells s.stepDegree))
      (both (onBlock (radial s) (JetSpline.mesh s.radialT s.radialX))
        (onBlock (polar s) (JetSpline.mesh s.polarT s.polarX))))


private def conjugateRule (t x : JetSpline.Axis) (odd : Bool) : Certificate (JetSpline.Data t x) [R0] where
  premise := ⟨[[]], tensorMap [_w,ε] => yieldTensors [ε]⟩
  conclusion := ⟨[[x.cells+1],[t.width,x.cells+1,x.depth],[t.width,x.cells,x.bubbles]],
    JetSpline.reflection t x odd true⟩

/-- flipKey.negKey fixes a nonaxisymmetric key when its temporal harmonic
and phase index vanish. In that case impose the two conjugate reflection rules. -/
def nonaxisCertificate (s : Layout) (key : Key) (_hm : key.azimuth ≠ 0)
    (_hr : 2 ≤ s.radialT.order) (_hp : 2 ≤ s.polarX.order) : Certificate (Data s) [R0] :=
  let c := certificate s
  if 2*key.timeLabel = key.azimuth ∧ key.phaseIndex = 0 then
    let radialRule := onBlock (radial s) (conjugateRule s.radialT s.radialX false)
    let polarRule := onBlock (polar s) (conjugateRule s.polarT s.polarX true)
    ⟨c.premise, both c.conclusion (both radialRule polarRule)⟩
  else c

private abbrev axisOffset (s : Layout) := polar s + polarSize s

/-- Append the real and imaginary axis coefficient, the origin edge, and
d+1 coefficients of Q in increasing degree. -/
abbrev AxisData (s : Layout) (d : Nat) := Vec (axisOffset s + 3 + (d+1))

private def baseInputs (s : Layout) (d : Nat) :
    TensorMap [AxisData s d,Vec s.parameters,R0,Vec 3] [Data s,Vec s.parameters,R0,Vec 3] :=
  tensorMap [w,q,σ,y] =>
    letTensor base : Data s := slice w 0;
    yieldTensors [base,q,σ,y]

/-- If the edge is interior, g(t)=1+e³ Q(0)+(t-e)³Q(t) joins the constant
tail through order two. For edge one the paper allows an unrestricted
normalized polynomial, which is 1+t Q(t). Only chart points t<1 occur. -/
private def origin (s : Layout) (d : Nat) (whole : Bool) :
    TensorMap [AxisData s d,R0] [C0,R0,R0] :=
  tensorMap [w,t] =>
    letTensor re0 : R0 := entry w (axisOffset s);
    letTensor im0 : R0 := entry w (axisOffset s+1);
    letTensor axis : C0 := ∑ᵀ over [re0,im0] => Expr.pair re0 im0;
    letTensor edge : R0 := entry w (axisOffset s+2);
    letTensor coef : Vec (d+1) := slice w (axisOffset s+3);
    letTensor v : R0 := ∑ᵀ over [t,edge] =>
      if whole then t else (t+edge-|t-edge|)/2;
    letTensor q : R0 := ∑ᵀ over [coef[j] as c,v] => c*v^(NatExpr.ofInt j);
    letTensor dq : R0 := ∑ᵀ over [coef[j] as c,v] =>
      c*Expr.toReal j*v^(NatExpr.ofInt (j-1));
    letTensor q0 : R0 := entry coef 0;
    letTensor g : R0 := ∑ᵀ over [v,edge,q,q0] =>
      if whole then 1+v*q else 1+edge^3*q0+(v-edge)^3*q;
    letTensor dg : R0 := ∑ᵀ over [v,edge,q,dq] =>
      if whole then q+v*dq else 3*(v-edge)^2*q+(v-edge)^3*dq;
    yieldTensors [axis,g,dg]

private def streamReduced (high : Nat) : TensorMap (Parts ++ [C0,R0,R0]) Components :=
  tensorMap [stream,swirl,phase,slope,t,x,y,r,axis,g,dg] =>
    letTensor f : C0 := ∑ᵀ over [stream[j] as z,axis,g,x] =>
      δ[j, 0] * (z + axis * Expr.toComplex (g*x));
    letTensor ft : C0 := ∑ᵀ over [stream[j] as z,axis,dg,x] =>
      δ[j, 1] * (z + axis * Expr.toComplex (dg*x));
    letTensor fx : C0 := ∑ᵀ over [stream[j] as z,axis,g] =>
      δ[j, 2] * (z + axis * Expr.toComplex g);
    letTensor p : R0 := ∑ᵀ over [t] => t*(1-t)^(high+1);
    letTensor dp : R0 := ∑ᵀ over [t] =>
      (1-t)^(high+1)-Expr.toReal (.integer (high+1))*t*(1-t)^high;
    letTensor ur : C0 := ∑ᵀ over [p,x,f,fx] =>
      Expr.toComplex p * (Expr.toComplex (2*x) * f - Expr.toComplex (polarFactor x) * fx);
    letTensor up : C0 := ∑ᵀ over [p,dp,t,f,ft,slope] =>
      -(Expr.toComplex (t*(1-t))*(Expr.toComplex dp*f + Expr.toComplex p*ft) +
        Expr.pair 2 slope * Expr.toComplex p * f);
    letTensor az : C0 := ∑ᵀ over [swirl[j] as z,p] => δ[j, 0]*Expr.toComplex p*z;
    yieldTensors [ur,up,az,phase,x,y,r]

/-- Axisymmetric branch with stream and swirl amplitudes. Both the scalar
origin correction and its derivative are computed from the packed polynomial. -/
def axisEvaluate (s : Layout) (degree extraHigh : Nat) (timeLabel phaseIndex : Int) (whole : Bool)
    (_ht : 2 ≤ s.radialT.order) (_hx : 2 ≤ s.radialX.order) :
    TensorMap [AxisData s degree,Vec s.parameters,R0,Vec 3] [C3] :=
  let key : Key := ⟨0,timeLabel,phaseIndex,0,extraHigh⟩
  let keep : TensorMap [AxisData s degree,Vec s.parameters,R0,Vec 3] [AxisData s degree] :=
    tensorMap [w,_q,_σ,_y] => yieldTensors [w]
  let same := pairMaps (pipeMaps (baseInputs s degree) (parts s key)) keep
  let args : TensorMap (Parts ++ [AxisData s degree]) [AxisData s degree,R0] :=
    tensorMap [_a,_b,_c,_h,t,_x,_y,_r,w] => yieldTensors [w,t]
  let keepParts : TensorMap (Parts ++ [AxisData s degree]) Parts :=
    tensorMap [a,b,c,h,t,x,y,r,_w] => yieldTensors [a,b,c,h,t,x,y,r]
  pipeMaps same (pipeMaps (pairMaps keepParts (pipeMaps args (origin s degree whole)))
    (pipeMaps (streamReduced extraHigh) cartesian))

private def streamRules (t x : JetSpline.Axis) (realCoef : Bool) :
    Certificate (JetSpline.Data t x) [R0] where
  premise := ⟨[[]], tensorMap [_w,ε] => yieldTensors [ε]⟩
  conclusion :=
    let reflect : Region (JetSpline.Data t x) [R0] :=
      ⟨[[x.cells+1],[t.width,x.cells+1,x.depth],[t.width,x.cells,x.bubbles]],
        JetSpline.reflection t x true false⟩
    let values := JetSpline.startAndReality t x
    if realCoef then both reflect ⟨[[x.width],[t.width,x.width]],values⟩
    else both reflect ⟨[[x.width]],pipeMaps values (tensorMap [start,_re] => yieldTensors [start])⟩

/-- The same witness supplies the axis coefficient, origin, phase, meshes and
both reflected jet tables. Reality is required precisely for a self-negative key. -/
def axisCertificate (s : Layout) (d : Nat) (timeLabel phaseIndex : Int) (whole : Bool)
    (_ht : 2 ≤ s.radialT.order) (_hx : 2 ≤ s.radialX.order) :
    Certificate (AxisData s d) [R0] where
  premise := ⟨[[]], tensorMap [_w,ε] => yieldTensors [ε]⟩
  conclusion :=
    let realCoef := decide (timeLabel = 0 ∧ phaseIndex = 0)
    let extras : Region (AxisData s d) [R0] := ⟨[[],[],[]],tensorMap [w,ε] =>
      letTensor edge : R0 := entry w (axisOffset s+2);
      letTensor upper : R0 := ∑ᵀ over [edge,ε] =>
        if whole then ε-|1-edge| else ε+1-edge;
      letTensor im0 : R0 := entry w (axisOffset s+1);
      letTensor reality : R0 := ∑ᵀ over [im0,ε] =>
        if realCoef then ε-|im0| else ε;
      yieldTensors [edge,upper,reality]⟩
    both extras (both (onBlock 0 (certificate s))
      (both (onBlock (radial s) (streamRules s.radialT s.radialX realCoef))
        (onBlock (polar s) (streamRules s.polarT s.polarX realCoef))))


/-- Real-field contribution of the entire symmetry orbit of a nonaxisymmetric
representative. Negation conjugates the key vector. Flipping the label
acts by the rotation D=diag(1,-1,-1) on both the query and the output.
If negation already gives the flipped key, count this pair only once. -/
def nonaxisOrbit (s : Layout) (key : Key) (hm : key.azimuth ≠ 0)
    (hr : 2 ≤ s.radialT.order) (hp : 2 ≤ s.polarX.order) :
    TensorMap [Data s,Vec s.parameters,R0,Vec 3] [Vec 3] :=
  let value := evaluate s key hm hr hp
  if 2*key.timeLabel = key.azimuth ∧ key.phaseIndex = 0 then
    pipeMaps value (tensorMap [a] =>
      letTensor out : Vec 3 := ∑ᵀ (i) over [a[i] as z] => 2*z.re;
      yieldTensors [out])
  else
    let flip : TensorMap [Data s,Vec s.parameters,R0,Vec 3] [Data s,Vec s.parameters,R0,Vec 3] :=
      tensorMap [w,q,σ,y] =>
        letTensor rot : Vec 3 := ∑ᵀ (j) over [y[j] as z] => (2*δ[j, 0]-1)*z;
        yieldTensors [w,q,σ,rot]
    pipeMaps (pairMaps value (pipeMaps flip value)) (tensorMap [a,b] =>
      letTensor out : Vec 3 := ∑ᵀ (j) over [a[j] as u,b[j] as v] =>
        2*(u.re + (2*δ[j, 0]-1)*v.re);
      yieldTensors [out])

/-- Flipping an axisymmetric key fixes the label. Count its conjugate once
more exactly when negation gives a distinct key. -/
def axisOrbit (s : Layout) (d extraHigh : Nat) (timeLabel phaseIndex : Int) (whole : Bool)
    (ht : 2 ≤ s.radialT.order) (hx : 2 ≤ s.radialX.order) :
    TensorMap [AxisData s d,Vec s.parameters,R0,Vec 3] [Vec 3] :=
  pipeMaps (axisEvaluate s d extraHigh timeLabel phaseIndex whole ht hx)
    (tensorMap [a] =>
      letTensor out : Vec 3 := ∑ᵀ (i) over [a[i] as z] =>
        if timeLabel = 0 ∧ phaseIndex = 0 then z.re else 2*z.re;
      yieldTensors [out])

end AlpogeBuckmaster.Translation.ProfileKey
