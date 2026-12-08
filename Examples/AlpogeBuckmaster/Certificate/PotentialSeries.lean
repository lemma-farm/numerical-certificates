import Certificate.JetSpline

namespace AlpogeBuckmaster.Translation.PotentialSeries
open NumericalCertificates RealNode JetSpline

abbrev Key := (ℤ × ℤ) × ℤ

inductive Component where
  | plus | minus | axial
  deriving DecidableEq

inductive Kind where
  | theta | phi | radialFlux | polarFlux | pressure
  deriving DecidableEq

def Kind.startBound (k : Kind) (nonAxis : Bool) : ℕ :=
  match k with
  | .theta | .phi => 2
  | .pressure => if nonAxis then 1 else 0
  | _ => 0

def Kind.endBound (k : Kind) : ℕ :=
  match k with
  | .phi => 1
  | _ => 2

def Kind.smoothOrder (k : Kind) : ℕ :=
  match k with
  | .theta | .phi => 1
  | _ => 0

structure ScalarLayout (P : TensorTy) where
  t : Axis
  x : Axis
  lowOrder : ℕ
  highOrder : ℕ
  axisPower : ℕ
  jet : TensorMap [P] [JetSpline.Data t x]

structure KeyLayout (P : TensorTy) where
  theta : Component → ScalarLayout P
  phi : Component → ScalarLayout P
  radialFlux : Component → ScalarLayout P
  polarFlux : Component → ScalarLayout P
  pressure : ScalarLayout P

structure Layout (P : TensorTy) where
  keys : List Key
  data : Key → KeyLayout P

def Key.nonAxis (κ : Key) : Bool := decide (κ.1.1 ≠ 0)

def ScalarLayout.startOrder (s : ScalarLayout P) (k : Kind) (nonAxis : Bool) : ℕ :=
  k.startBound nonAxis - s.lowOrder

def ScalarLayout.endOrder (s : ScalarLayout P) (k : Kind) : ℕ :=
  k.endBound - s.highOrder

def ScalarLayout.ordersValid (s : ScalarLayout P) (k : Kind) (nonAxis : Bool) : Prop :=
  k.smoothOrder ≤ s.t.order ∧ k.smoothOrder ≤ s.x.order ∧
  s.startOrder k nonAxis ≤ s.t.depth ∧ s.endOrder k ≤ s.t.depth ∧
  (k = .pressure → nonAxis = true → 1 ≤ s.axisPower)

instance (s : ScalarLayout P) (k : Kind) (nonAxis : Bool) : Decidable (s.ordersValid k nonAxis) := by
  unfold ScalarLayout.ordersValid
  infer_instance

def coeffAt (t x : Axis) (w : Slot Γ (JetSpline.Data t x)) (i j : ℕ) : Step Γ ⟨.complex,[]⟩ :=
  ∑ᵀ over [w[h] as z] =>
    let a := .integer (t.cells+1+(x.cells+1)+2*(i*x.width+j))
    Expr.pair (δ[h, a] * z) (δ[h, a+1] * z)

def zeroCheck (t x : Axis) (i j : ℕ) : Region (JetSpline.Data t x) [R0] :=
  ⟨[[]], tensorMap [w,ε] =>
    letTensor a : ⟨.complex,[]⟩ := coeffAt t x w i j;
    letTensor out : R0 := ∑ᵀ over [a,ε] => ε - |a|;
    yieldTensors [out]⟩

def constantCheck (t x : Axis) (j : ℕ) : Region (JetSpline.Data t x) [R0] :=
  ⟨[[]], tensorMap [w,ε] =>
    letTensor a : ⟨.complex,[]⟩ := coeffAt t x w 0 0;
    letTensor b : ⟨.complex,[]⟩ := coeffAt t x w 0 j;
    letTensor out : R0 := ∑ᵀ over [a,b,ε] => ε - |a-b|;
    yieldTensors [out]⟩

def startChecks (s : ScalarLayout P) (k : Kind) (nonAxis : Bool) :=
  (List.range (s.startOrder k nonAxis)).flatMap fun i =>
    (List.range s.x.width).map fun j => zeroCheck s.t s.x i j

def endChecks (s : ScalarLayout P) (k : Kind) :=
  (List.range (s.endOrder k)).flatMap fun p =>
    (List.range s.x.width).map fun j => zeroCheck s.t s.x (s.t.cells*s.t.depth+p) j

def endColumns (x : Axis) : List ℕ :=
  ((List.range (x.cells+1)).filter (fun k => k ≤ 1 ∨ x.cells-1 ≤ k)).flatMap
    (fun k => (List.range x.depth).map fun p => k*x.depth+p) ++
  ((List.range x.cells).filter (fun i => i = 0 ∨ x.cells-1 ≤ i)).flatMap
    (fun i => (List.range x.bubbles).map fun p => x.nodes+i*x.bubbles+p)

def axisChecks (s : ScalarLayout P) (k : Kind) (nonAxis : Bool) :=
  if (k = .theta ∨ k = .phi) ∧ nonAxis = true ∧ s.axisPower = 0 then
    (List.range s.t.width).flatMap fun i => (endColumns s.x).map fun j => zeroCheck s.t s.x i j
  else []

def startRowChecks (s : ScalarLayout P) (k : Kind) (nonAxis : Bool) :=
  if k = .pressure ∧ nonAxis = false ∧ s.lowOrder = 0 then
    ((List.range (s.x.cells+1)).flatMap fun i =>
      (List.range s.x.depth).map fun p =>
        if p = 0 then constantCheck s.t s.x (i*s.x.depth)
        else zeroCheck s.t s.x 0 (i*s.x.depth+p)) ++
    (List.range (s.x.cells*s.x.bubbles)).map (fun j => zeroCheck s.t s.x 0 (s.x.nodes+j))
  else []

def orderCheck (s : ScalarLayout P) (k : Kind) (nonAxis : Bool) : Region (JetSpline.Data s.t s.x) [R0] :=
  if s.ordersValid k nonAxis then
    ⟨[[]], tensorMap [_w,ε] => yieldTensors [ε]⟩
  else
    ⟨[[]], tensorMap [_w,_ε] =>
      letTensor out : R0 := ∑ᵀ over [] => 0;
      yieldTensors [out]⟩

def scalarChecks (s : ScalarLayout P) (k : Kind) (nonAxis : Bool) :
    List (Region (JetSpline.Data s.t s.x) [R0]) :=
  (mesh s.t s.x).conclusion :: orderCheck s k nonAxis ::
    startChecks s k nonAxis ++ endChecks s k ++ axisChecks s k nonAxis ++ startRowChecks s k nonAxis

def onScalar (s : ScalarLayout P) (r : Region (JetSpline.Data s.t s.x) [R0]) : Region P [R0] :=
  let w : TensorMap [P,R0] [P] := tensorMap [w,_ε] => yieldTensors [w]
  let ε : TensorMap [P,R0] [R0] := tensorMap [_w,ε] => yieldTensors [ε]
  ⟨r.shapes, ((w.pipeMaps s.jet).pairMaps ε).pipeMaps r.residuals⟩

def checks (s : Layout P) : List (Region P [R0]) :=
  s.keys.flatMap fun κ =>
    let K := s.data κ
    let forKind := fun k a => (scalarChecks a k κ.nonAxis).map (onScalar a)
    [Component.plus, .minus, .axial].flatMap (fun c =>
      forKind .theta (K.theta c) ++ forKind .phi (K.phi c) ++
      forKind .radialFlux (K.radialFlux c) ++ forKind .polarFlux (K.polarFlux c)) ++
      forKind .pressure K.pressure

/-- The order and coefficient checks read the same scalar-jet views as the decoder. -/
def certificate (s : Layout P) : Certificate P [R0] where
  premise := ⟨[[]], tensorMap [_w,ε] => yieldTensors [ε]⟩
  conclusion := (checks s).foldr Region.inter ⟨[], tensorMap [_w,_ε] => yieldTensors []⟩

end AlpogeBuckmaster.Translation.PotentialSeries
