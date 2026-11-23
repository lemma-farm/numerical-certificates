import Certificate.PressureKey
import Certificate.JoinedScalar
import Certificate.ShiftEnclosure

namespace AlpogeBuckmaster.Translation.PressureShape
open NumericalCertificates RealNode Splines
open ShiftEnclosure (readAt slice)

abbrev tag (key : PressureKey.Key) : ℤ × ℤ × ℤ :=
  (key.azimuth,key.timeLabel,key.phaseIndex)

abbrev orders (key : PressureKey.Key) : ℕ × ℕ × ℕ :=
  (key.lowOrder,key.highOrder,key.axisOrder)

/-- All keys of a pressure field use one full rectangular mesh. Polynomial
degrees are unrestricted. The label permutations are static. -/
structure FieldLayout where
  tExtra : ℕ
  xExtra : ℕ
  dt : ℕ
  dx : ℕ
  count : ℕ
  key : Fin count → PressureKey.Key
  neg : Fin count → Fin count
  flip : Fin count → Fin count
  key_injective : Function.Injective (fun i => tag (key i))
  neg_tag : ∀ i, tag (key (neg i)) =
    (-(key i).azimuth,-(key i).timeLabel,-(key i).phaseIndex)
  flip_tag : ∀ i, tag (key (flip i)) =
    (-(key i).azimuth,(key i).timeLabel-(key i).azimuth,(key i).phaseIndex)
  neg_orders : ∀ i, orders (key (neg i)) = orders (key i)
  flip_orders : ∀ i, orders (key (flip i)) = orders (key i)
  high : ∀ i, 2 ≤ (key i).highOrder
  axis_nonzero : ∀ i, (key i).azimuth ≠ 0 → 1 ≤ (key i).axisOrder
  axis_zero : ∀ i, (key i).azimuth = 0 → (key i).axisOrder = 0

abbrev FieldLayout.nt (f : FieldLayout) := f.tExtra + 1
abbrev FieldLayout.nx (f : FieldLayout) := f.xExtra + 1

def FieldLayout.coeffWidth (f : FieldLayout) := 2*f.nt*f.nx*(f.dt+1)*(f.dx+1)
def FieldLayout.width (f : FieldLayout) := f.nt+1+(f.nx+1)+f.count*f.coeffWidth

structure Layout (k : ℕ) where
  centre : FieldLayout
  tangent : Fin k → FieldLayout

def Layout.field (s : Layout k) : Fin (k+1) → FieldLayout := Fin.cases s.centre s.tangent
def Layout.offset (s : Layout k) (i : Fin (k+1)) :=
  ((List.ofFn (fun j => (s.field j).width)).take i.val).sum

abbrev Data (s : Layout k) := Vec ((List.ofFn (fun i => (s.field i).width)).sum)

abbrev FieldCoeffs (f : FieldLayout) := Coeffs f.nt f.nx f.dt f.dx

def coefficientBase (f : FieldLayout) (offset : ℕ) (k : Fin f.count) :=
  offset + (f.nt+1) + (f.nx+1) + k.val*f.coeffWidth

def address (f : FieldLayout) (offset : ℕ) (k : Fin f.count)
    (i j p q ri : ℕ) : ℕ :=
  coefficientBase f offset k + 2*(((i*f.nx+j)*(f.dt+1)+p)*(f.dx+1)+q)+ri

def readCoefficients (f : FieldLayout) (offset : ℕ) (k : Fin f.count)
    (w : Slot Γ (Vec n)) : Step Γ (FieldCoeffs f) :=
  ∑ᵀ (i,j,p,q) over [w[h] as a] =>
    let index := .integer (coefficientBase f offset k) +
      2*(((i * .integer f.nx+j) * .integer (f.dt+1)+p) * .integer (f.dx+1)+q)
    Expr.pair (δ[h,index]*a) (δ[h,index+1]*a)

def height (f : FieldLayout) (offset : ℕ) (w : Slot Γ (Vec n)) : Step Γ (Vec (f.nx+1)) :=
  ∑ᵀ (j) over [w[h] as a] => δ[h, .integer (offset+(f.nt+1)) + j] * (2*a-1)

def meshChecks (f : FieldLayout) (offset n : ℕ) : Region (Vec n) [R0] :=
  let radial : TensorMap [Vec n,R0] [Vec (f.nt+1),R0] :=
    tensorMap [w,ε] =>
      letTensor t : Vec (f.nt+1) := slice w offset;
      yieldTensors [t,ε]
  let transverse : TensorMap [Vec n,R0] [Vec (f.nx+1),R0] :=
    tensorMap [w,ε] =>
      letTensor x : Vec (f.nx+1) := slice w (offset+(f.nt+1));
      yieldTensors [x,ε]
  (JoinedScalar.axisCheck radial).inter (JoinedScalar.axisCheck transverse)

def joinCheck (f : FieldLayout) (offset n : ℕ) (k : Fin f.count) : Region (Vec n) [R0] :=
  JoinedScalar.interiorCheck (tensorMap [w,ε] =>
    letTensor t : Vec (f.nt+1) := slice w offset;
    letTensor x : Vec (f.nx+1) := height f offset w;
    letTensor c : FieldCoeffs f := readCoefficients f offset k w;
    yieldTensors [c,t,x,ε]) 0

/-- Exact affine equalities between individual real storage coordinates. -/
def equalityCheck (a b : ℕ) (sign shift : ℤ) : Region (Vec n) [R0] :=
  ⟨[[]],tensorMap [w,ε] =>
    letTensor x : R0 := readAt w a;
    letTensor y : R0 := readAt w b;
    letTensor r : R0 := ∑ᵀ over [x,y,ε] =>
      ε - |x - Expr.toReal (.integer sign)*y - Expr.toReal (.integer shift)|;
    yieldTensors [r]⟩

def empty : Region (Vec n) [R0] := ⟨[],.ret .nil⟩

def meshSymmetry (f : FieldLayout) (offset n : ℕ) : List (Region (Vec n) [R0]) :=
  let start := offset+(f.nt+1)
  (List.finRange (f.nx+1)).map fun j =>
    equalityCheck (start+j.val) (start+j.rev.val) (-1) 1

def coefficientChecks (f : FieldLayout) (offset n : ℕ) (k : Fin f.count) : List (Region (Vec n) [R0]) :=
  let neg := f.neg k
  let flip := f.flip k
  (List.finRange f.nt).flatMap fun (i : Fin f.nt) =>
    (List.finRange f.nx).flatMap fun (j : Fin f.nx) =>
    (List.finRange (f.dt+1)).flatMap fun (p : Fin (f.dt+1)) =>
    (List.finRange (f.dx+1)).flatMap fun (q : Fin (f.dx+1)) =>
    (List.finRange 2).flatMap fun (ri : Fin 2) =>
      [equalityCheck (address f offset neg i j p q ri) (address f offset k i j p q ri)
        ((-1 : ℤ)^ri.val) 0,
       equalityCheck (address f offset flip i j p q ri) (address f offset k i j.rev p q ri)
        ((-1 : ℤ)^q.val) 0]

def traceCheck (f : FieldLayout) (offset n : ℕ) (k : Fin f.count) : List (Region (Vec n) [R0]) :=
  if (f.key k).lowOrder = 0 then
    (List.finRange f.nx).flatMap fun (j : Fin f.nx) =>
    (List.finRange (f.dx+1)).flatMap fun (q : Fin (f.dx+1)) =>
    (List.finRange 2).map fun (ri : Fin 2) =>
      equalityCheck (address f offset k 0 j 0 q ri) (address f offset k 0 0 0 0 ri)
        (if (f.key k).azimuth = 0 ∧ q.val = 0 then 1 else 0) 0
  else []

def fieldChecks (f : FieldLayout) (offset n : ℕ) : List (Region (Vec n) [R0]) :=
  meshChecks f offset n :: meshSymmetry f offset n ++
    (List.finRange f.count).flatMap fun i =>
      joinCheck f offset n i :: coefficientChecks f offset n i ++ traceCheck f offset n i

def checks (s : Layout k) : List (Region (Data s) [R0]) :=
  (List.finRange (k+1)).flatMap fun i => fieldChecks (s.field i) (s.offset i) (Data s).shape.head!

/-- One positive slack certifies all joins, reflected signs and origin traces
of the centre and each tangent. -/
def certificate (s : Layout k) : Certificate (Data s) [R0] where
  premise := ⟨[[]],tensorMap [_w,ε] => yieldTensors [ε]⟩
  conclusion := (checks s).foldr Region.inter empty

end AlpogeBuckmaster.Translation.PressureShape
