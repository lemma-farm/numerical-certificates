import Certificate.EnergyLeafLowSlots
import Certificate.EnergyLeafScalarPrograms

namespace AlpogeBuckmaster.Translation.EnergyLeaf.FaceRows
open NumericalCertificates RealNode CellPolynomials

abbrev Walls := [R0,R0,R0,R0]

inductive PowerForm where
  | plain
  | derivative
  | radialDerivative

/-- Integrates one volume test times one segment test. The shifted derivative
keeps the exponent of the original radial monomial. -/
def moment (q d : ℕ) (form : PowerForm) :
    TensorMap [Vec (q+1), Vec (d+1), R0,R0] [C0] :=
  tensorMap [volume, test, lo, hi] =>
    letTensor value : C0 := ∑ᵀ over [volume[i] as u, test[j] as v, lo, hi] =>
      let exponent := match form with
        | .derivative => i+j
        | _ => i+j+1
      let factor := match form with
        | .plain => 1
        | .derivative => Expr.toReal i
        | .radialDerivative => Expr.toReal (i+1)
      Expr.toComplex (u * v * factor *
        ((hi ^ NatExpr.ofInt exponent - lo ^ NatExpr.ofInt exponent) / Expr.toReal exponent));
    yieldTensors [value]

def endpoint (q : ℕ) (radial : Bool) : TensorMap [Vec (q+1),R0] [C0] :=
  tensorMap [volume, x] =>
    letTensor value : C0 := ∑ᵀ over [volume[i] as u, x] =>
      Expr.toComplex (u * x ^ NatExpr.ofInt (if radial then i+1 else i));
    yieldTensors [value]

/-- A selected test row, with its own segment endpoints. -/
structure SideTest (P : TensorTy) where
  degree : ℕ
  coefficients : TensorMap [P] [Vec (degree+1)]
  bounds : TensorMap [P] [R0,R0]

/-- Static selectors for one column. Each side and component select at most
one test row of that kind. The semantic links identify the matching datum. -/
structure Column (P : TensorTy) where
  corner : Fin 2 → Fin 2 → Fin 3 → Bool
  gradient : Fin 4 → Fin 3 → Option (SideTest P)
  velocity : Fin 4 → Fin 3 → Option (SideTest P)

def Column.empty (P : TensorTy) : Column P :=
  ⟨fun _ _ _ => false, fun _ _ => none, fun _ _ => none⟩

def Column.cornerEntry (P : TensorTy) (i j : Fin 2) (a : Fin 3) : Column P :=
  { Column.empty P with corner := fun r z b => decide (r = i ∧ z = j ∧ b = a) }

def Column.gradientEntry (P : TensorTy) (sides : Fin 4 → Bool) (a : Fin 3) (test : SideTest P) :
    Column P :=
  { Column.empty P with gradient := fun e b => if sides e ∧ b = a then some test else none }

def Column.velocityEntry (P : TensorTy) (sides : Fin 4 → Bool) (a : Fin 3) (test : SideTest P) :
    Column P :=
  { Column.empty P with velocity := fun e b => if sides e ∧ b = a then some test else none }

def zero (P : TensorTy) : TensorMap [P] [C0] := complexLiteral 0 0

def combine (P : TensorTy) (u v w : TensorMap [P] [C0]) (s t j : ℤ) :
    TensorMap [P] [C0] :=
  ((u.pairMaps v).pairMaps w).pipeMaps <|
    tensorMap [x,y,z] =>
      letTensor value : C0 := ∑ᵀ over [x,y,z] =>
        Expr.toComplex (Expr.toReal (.integer s)) * x +
        Expr.toComplex (Expr.toReal (.integer t)) * y +
        Expr.toComplex (Expr.toReal (.integer j)) * z;
      yieldTensors [value]

def turn (P : TensorTy) (u v : TensorMap [P] [C0]) (k s : ℤ) :
    TensorMap [P] [C0] :=
  (u.pairMaps v).pipeMaps <|
    tensorMap [x,y] =>
      letTensor value : C0 := ∑ᵀ over [x,y] =>
        Expr.pair 0 (Expr.toReal (.integer k)) * x + Expr.toComplex (Expr.toReal (.integer s)) * y;
      yieldTensors [value]

def divideByRadius (P : TensorTy) (u : TensorMap [P] [C0]) (r : TensorMap [P] [R0]) :
    TensorMap [P] [C0] :=
  (u.pairMaps r).pipeMaps <|
    tensorMap [x,rad] =>
      letTensor value : C0 := ∑ᵀ over [x,rad] => Expr.toComplex (1 / rad) * x;
      yieldTensors [value]

def sideSlot (e : Fin 4) : Slot Walls R0 :=
  if e.val = 0 then .here else if e.val = 1 then .next .here
  else if e.val = 2 then .next (.next .here) else .next (.next (.next .here))

def wall (walls : TensorMap [P] Walls) (e : Fin 4) : TensorMap [P] [R0] :=
  walls.pipeMaps (.ret (.cons (sideSlot e) .nil))

def sideTerm (P : TensorTy) (q : ℕ) (volume : TensorMap [P] [Vec (q+1)])
    (form : PowerForm) (data : Option (SideTest P)) : TensorMap [P] [C0] :=
  match data with
  | none => zero P
  | some data => ((volume.pairMaps data.coefficients).pairMaps data.bounds).pipeMaps
      (moment q data.degree form)

def cornerTerm (P : TensorTy) (q : ℕ) (volume : TensorMap [P] [Vec (q+1)])
    (radial active : Bool) (x : TensorMap [P] [R0]) : TensorMap [P] [C0] :=
  if active then (volume.pairMaps x).pipeMaps (endpoint q radial) else zero P

def baseEntry (P : TensorTy) (q : ℕ) (radial height : TensorMap [P] [Vec (q+1)])
    (walls : TensorMap [P] Walls) (data : Column P) (k : ℤ) (e : Fin 4) (a b : Fin 3) :
    TensorMap [P] [C0] :=
  let volume := if e.val < 2 then height else radial
  let velocity (a : Fin 3) (form : PowerForm) := sideTerm P q volume form (data.velocity e a)
  let gradient := sideTerm P q volume .plain (data.gradient e a)
  let azimuth := if a = 0 then turn P (velocity 0 .plain) (velocity 1 .plain) k (-1)
    else if a = 1 then turn P (velocity 1 .plain) (velocity 0 .plain) k 1
    else turn P (velocity a .plain) (zero P) k 0
  if e.val < 2 then
    if b = 2 then
      let i : Fin 2 := if e.val = 0 then 0 else 1
      combine P
        (cornerTerm P q height false (data.corner i 1 a) (wall walls 3))
        (cornerTerm P q height false (data.corner i 0 a) (wall walls 2))
        (velocity a .derivative) 1 (-1) (-1)
    else if b = 1 then divideByRadius P azimuth (wall walls e)
    else gradient
  else
    if b = 0 then
      let j : Fin 2 := if e.val = 2 then 0 else 1
      combine P
        (cornerTerm P q radial true (data.corner 1 j a) (wall walls 1))
        (cornerTerm P q radial true (data.corner 0 j a) (wall walls 0))
        (velocity a .radialDerivative) 1 (-1) (-1)
    else if b = 1 then azimuth
    else gradient

def strainEntry (P : TensorTy) (q : ℕ) (radial height : TensorMap [P] [Vec (q+1)])
    (walls : TensorMap [P] Walls) (data : Column P) (k : ℤ) (e : Fin 4) (a b : Fin 3) :
    TensorMap [P] [C0] :=
  let base := baseEntry P q radial height walls data k e
  if e.val < 2 ∧ a = 0 ∧ b = 0 then
    combine P (base 1 1) (base 2 2) (zero P) (-1) (-1) 0
  else if 2 ≤ e.val ∧ a = 2 ∧ b = 2 then
    combine P (base 0 0) (base 1 1) (zero P) (-1) (-1) 0
  else base a b

end AlpogeBuckmaster.Translation.EnergyLeaf.FaceRows
