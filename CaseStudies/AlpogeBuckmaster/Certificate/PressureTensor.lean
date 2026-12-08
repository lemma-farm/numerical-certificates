import Certificate.CartesianChartJet
import Certificate.PressureTensorSpline

namespace AlpogeBuckmaster.Translation.PressureShape
open NumericalCertificates RealNode ProfileKey
open private slice entry stepInputs moved from Certificate.ProfileKey
open private inputRefs from NumericalCertificates.DSL

abbrev axisStub : JetSpline.Axis := ⟨1,1,0⟩

abbrev evaluationLayout (c : ProfileField.Chart) : ProfileKey.Layout :=
  ⟨⟨axisStub,axisStub,axisStub,axisStub,le_rfl,le_rfl,le_rfl,le_rfl⟩,
    c.stepCells,c.stepDegree,c.parameters⟩

abbrev evaluationKey (k : PressureKey.Key) : ProfileKey.Key :=
  ⟨k.azimuth,k.timeLabel,k.phaseIndex,0,0⟩

abbrev Result := [R0,R0,Vec 3]
abbrev Directions := [Vec 3,Vec 3,Vec 3,Vec 3]
abbrev PreparedArgs (s : ProfileKey.Layout) (n : ℕ) := Vec n :: Prepared s
abbrev AtPoint (s : ProfileKey.Layout) (n : ℕ) := PreparedArgs s n ++ Directions
abbrev Input (c : ProfileField.Chart) (n m : ℕ) := [Vec n,Vec m,Vec c.parameters,R0,Vec 3]

def pressureChart (c : ProfileField.Chart) : TensorMap (Input c n m) (PreparedArgs (evaluationLayout c) m) :=
  let s := evaluationLayout c
  let header : TensorMap (Input c n m) [ProfileKey.Data s,Vec c.parameters,R0,Vec 3] :=
    tensorMap [w,_p,q,σ,y] =>
      letTensor data : ProfileKey.Data s := slice w 0;
      yieldTensors [data,q,σ,y]
  let p : TensorMap (Input c n m) [Vec m] :=
    .ret (.cons (.next .here) .nil)
  pairMaps p (pipeMaps header (prepare s))

def pressureDirections (s : ProfileKey.Layout) : TensorMap (PreparedArgs s n) Directions :=
  let project : TensorMap (PreparedArgs s n) [ProfileKey.Data s,Vec 3,R0] :=
    .ret (.cons (Slot.here.next) (.cons (Slot.here.next.next.next.next)
      (.cons (Slot.here.next.next.next.next.next) .nil)))
  let args : TensorMap [ProfileKey.Data s,Vec 3,R0] [Vec 3,R0,R0] :=
    tensorMap [w,y,r] =>
      letTensor L : R0 := entry w 0;
      yieldTensors [y,r,L]
  pipeMaps project (pipeMaps args cartesianChartJet)

def pressurePoint (c : ProfileField.Chart) : TensorMap (Input c n m) (AtPoint (evaluationLayout c) m) :=
  pipeMaps (pressureChart c) <|
    pairMaps (.ret (inputRefs _)) (pressureDirections (evaluationLayout c))

def pressureSplineArgs (s : ProfileKey.Layout) (f : FieldLayout) (off : ℕ) (k : Fin f.count) :
    TensorMap (AtPoint s n) [Vec (f.nt+1),Vec (f.nx+1),FieldCoeffs f,R0,R0] :=
  let project : TensorMap (AtPoint s n) [Vec n,R0,R0] :=
    .ret (.cons .here (.cons (Slot.here.next.next) (.cons (Slot.here.next.next.next) .nil)))
  pipeMaps project <| tensorMap [p,t,x] =>
    letTensor tk : Vec (f.nt+1) := ShiftEnclosure.slice p off;
    letTensor xk : Vec (f.nx+1) := height f off p;
    letTensor coefs : FieldCoeffs f := readCoefficients f off k p;
    yieldTensors [tk,xk,coefs,t,x]

private def prefixSlot (tail : List TensorTy) : Slot Γ a → Slot (Γ ++ tail) a
  | .here => .here
  | .next s => .next (prefixSlot tail s)

def pressurePhaseArgs (s : ProfileKey.Layout) : TensorMap (AtPoint s n) (Prepared s) :=
  .ret (TensorMap.renameRefs (fun i => .next (prefixSlot Directions i)) (inputRefs (Prepared s)))

def pressurePhaseMap (s : ProfileKey.Layout) (k : PressureKey.Key) : TensorMap (Prepared s) [C0,R0] :=
  pipeMaps (pairMaps (pipeMaps (stepInputs s) (StepPhase.evaluate s.stepCells s.stepDegree))
    (basePhase s (evaluationKey k))) (moved (evaluationKey k))

def pressureChartArgs (s : ProfileKey.Layout) : TensorMap (AtPoint s n) (R0::R0::Directions) :=
  .ret (.cons (Slot.here.next.next) (.cons (Slot.here.next.next.next)
    (.cons (Slot.here.next.next.next.next.next.next.next.next.next) (.cons (Slot.here.next.next.next.next.next.next.next.next.next.next)
      (.cons (Slot.here.next.next.next.next.next.next.next.next.next.next.next) (.cons (Slot.here.next.next.next.next.next.next.next.next.next.next.next.next) .nil))))))

abbrev KeyParts := [C0,C0,C0,C0,R0,R0,R0] ++ Directions

private def pressureWeights (k : PressureKey.Key) : TensorMap [R0,R0] [R0,R0,R0] :=
  tensorMap [t,x] =>
    letTensor w : R0 := ∑ᵀ over [t,x] =>
      t^(k.lowOrder)*(1-t)^(k.highOrder)*((1 : Expr _ .real)-x^2)^(k.axisOrder);
    letTensor wt : R0 := ∑ᵀ over [t,x] =>
      (Expr.toReal (.integer k.lowOrder)*t^(k.lowOrder-1)*(1-t)^(k.highOrder) -
        Expr.toReal (.integer k.highOrder)*t^(k.lowOrder)*(1-t)^(k.highOrder-1)) *
        ((1 : Expr _ .real)-x^2)^(k.axisOrder);
    letTensor wx : R0 := ∑ᵀ over [t,x] =>
      (-2)*x*Expr.toReal (.integer k.axisOrder)*t^(k.lowOrder)*(1-t)^(k.highOrder)*
        ((1 : Expr _ .real)-x^2)^(k.axisOrder-1);
    yieldTensors [w,wt,wx]

private def pressureWeighted : TensorMap [C0,C0,C0,R0,R0,R0] [C0,C0,C0] :=
  tensorMap [a,atr,ax,w,wt,wx] =>
    letTensor b : C0 := ∑ᵀ over [a,w] => a*Expr.toComplex w;
    letTensor bt : C0 := ∑ᵀ over [a,atr,w,wt] => atr*Expr.toComplex w+a*Expr.toComplex wt;
    letTensor bx : C0 := ∑ᵀ over [a,ax,w,wx] => ax*Expr.toComplex w+a*Expr.toComplex wx;
    yieldTensors [b,bt,bx]

private def pressureReduce (k : PressureKey.Key) :
    TensorMap ([C0,C0,C0,C0,R0] ++ Directions) Result :=
  tensorMap [b,bt,bx,phase,slope,lr,dt,dx,da] =>
    letTensor value : R0 := ∑ᵀ over [phase,b] => (phase*b).re;
    letTensor time : R0 := ∑ᵀ over [phase,b] =>
      (phase*Expr.pair 0 (2*Expr.pi*Expr.toReal (.integer (2*k.timeLabel-k.azimuth)))*b).re;
    letTensor grad : Vec 3 := ∑ᵀ (j) over [phase,b,bt,bx,slope,lr[j] as rj,dt[j] as tj,dx[j] as xj,da[j] as aj] =>
      let h := Expr.toReal (.integer ((azimuthOrder : ℤ)*k.azimuth))*aj+slope*rj
      (phase*(bt*Expr.toComplex tj+bx*Expr.toComplex xj+Expr.pair 0 h*b)).re;
    yieldTensors [value,time,grad]

/-- Contract the raw polynomial and its two partials with the chart, weight,
and phase derivatives. The outputs are pressure, time derivative and gradient. -/
def pressureContract (k : PressureKey.Key) : TensorMap KeyParts Result :=
  let amplitudes : TensorMap KeyParts [C0,C0,C0] :=
    tensorMap [a,atr,ax,_phase,_slope,_t,_x,_lr,_dt,_dx,_da] => yieldTensors [a,atr,ax]
  let coords : TensorMap KeyParts [R0,R0] :=
    tensorMap [_a,_atr,_ax,_phase,_slope,t,x,_lr,_dt,_dx,_da] => yieldTensors [t,x]
  let phaseDirection : TensorMap KeyParts ([C0,R0] ++ Directions) :=
    tensorMap [_a,_atr,_ax,phase,slope,_t,_x,lr,dt,dx,da] => yieldTensors [phase,slope,lr,dt,dx,da]
  let amplitude := pipeMaps (pairMaps amplitudes (pipeMaps coords (pressureWeights k))) pressureWeighted
  pipeMaps (pairMaps amplitude phaseDirection) (pressureReduce k)

def pressureKeyAt (s : ProfileKey.Layout) (f : FieldLayout) (off : ℕ) (k : Fin f.count) :
    TensorMap (AtPoint s n) Result :=
  let key := f.key k
  let spline := pipeMaps (pressureSplineArgs s f off k) (splineJet f)
  let phase := pipeMaps (pressurePhaseArgs s) (pressurePhaseMap s key)
  pipeMaps (pairMaps spline (pairMaps phase (pressureChartArgs s))) (pressureContract key)

def zeroResult (Γ : List TensorTy) : TensorMap Γ Result :=
  .bind (t := R0) (∑ᵀ over [] => 0) <| .bind (t := Vec 3) (∑ᵀ (j) over [] => 0) <|
    .ret (.cons (.next .here) (.cons (.next .here) (.cons .here .nil)))

def addResults : TensorMap (Result ++ Result) Result :=
  tensorMap [a,b,c,d,e,f] =>
    letTensor p : R0 := ∑ᵀ over [a,d] => a+d;
    letTensor t : R0 := ∑ᵀ over [b,e] => b+e;
    letTensor g : Vec 3 := ∑ᵀ (j) over [c[j] as l,f[j] as r] => l+r;
    yieldTensors [p,t,g]

def sumResults (maps : List (TensorMap Γ Result)) : TensorMap Γ Result :=
  maps.foldr (fun a b => pipeMaps (pairMaps a b) addResults) (zeroResult Γ)

def pressureFieldAt (s : ProfileKey.Layout) (f : FieldLayout) (off : ℕ) :
    TensorMap (AtPoint s n) Result :=
  sumResults ((List.finRange f.count).map (pressureKeyAt s f off))

def coefficientAt (s : ProfileKey.Layout) (i : Fin s.parameters) :
    TensorMap (AtPoint s n) [R0] :=
  let project : TensorMap (AtPoint s n) [Vec s.parameters] := .ret (.cons (Slot.here.next.next.next.next.next.next.next) .nil)
  pipeMaps project <| tensorMap [q] =>
    letTensor a : R0 := ∑ᵀ over [q[j] as z] => δ[j,.integer i.val]*z;
    yieldTensors [a]

def scaleResult : TensorMap (R0 :: Result) Result :=
  tensorMap [a,p,t,g] =>
    letTensor v : R0 := ∑ᵀ over [a,p] => a*p;
    letTensor d : R0 := ∑ᵀ over [a,t] => a*t;
    letTensor h : Vec 3 := ∑ᵀ (j) over [a,g[j] as z] => a*z;
    yieldTensors [v,d,h]

def affineAt (c : ProfileField.Chart) (s : Layout c.parameters) :
    TensorMap (AtPoint (evaluationLayout c) (Data s).shape.head!) Result :=
  let l := evaluationLayout c
  let field := fun j : Fin (c.parameters+1) => pressureFieldAt l (s.field j) (s.offset j)
  let tangents := (List.finRange c.parameters).map fun i =>
    pipeMaps (pairMaps (coefficientAt l i) (field i.succ)) scaleResult
  sumResults (field 0 :: tangents)

/-- Packed pressure family and the shared packed velocity phase header, at the
same parameter, time and Cartesian point. -/
def evaluatePressure (c : ProfileField.Chart) (s : Layout c.parameters) :
    TensorMap (Input c n (Data s).shape.head!) Result :=
  pipeMaps (pressurePoint c) (affineAt c s)

end AlpogeBuckmaster.Translation.PressureShape
