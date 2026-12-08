import Certificate.ShiftEnclosure

namespace AlpogeBuckmaster.Translation.FrozenEnclosure
open NumericalCertificates RealNode
open ShiftEnclosure (readAt slice referenceField positions normSq distance envelope mass)

/-- Extend the shift candidate with the two frozen-form numbers and the model
gradient heights, using the existing reference field, step, and knots. -/
abbrev shiftWidth (s : ShiftEnclosure.Layout) := (ShiftEnclosure.Data s).shape.head!
abbrev strainSlot (s : ShiftEnclosure.Layout) := shiftWidth s
abbrev cubicSlot (s : ShiftEnclosure.Layout) := shiftWidth s + 1
abbrev heightOffset (s : ShiftEnclosure.Layout) := shiftWidth s + 2
abbrev Data (s : ShiftEnclosure.Layout) := Vec (heightOffset s + (s.shells + 2))
abbrev Tests := [R0, R0, Vec 3, Vec 3]
abbrev Args (s : ShiftEnclosure.Layout) := Data s :: Tests

def shiftInput (s : ShiftEnclosure.Layout) : TensorMap (Args s) (ShiftEnclosure.Data s :: ShiftEnclosure.Tests s) :=
  tensorMap [w, ε, σ, y, z] =>
    letTensor sh : ShiftEnclosure.Data s := slice w 0;
    letTensor q : Vec s.chart.parameters := ∑ᵀ (i) over [] => 0;
    yieldTensors [sh, ε, q, σ, y, z]

def positioned (s : ShiftEnclosure.Layout) :
    TensorMap (Args s) [ShiftEnclosure.Data s, R0, Vec 3, Vec 3, R0] :=
  let retain : TensorMap (ShiftEnclosure.Data s :: ShiftEnclosure.Tests s) [ShiftEnclosure.Data s, R0] :=
    tensorMap [w, _ε, _q, σ, _y, _z] => yieldTensors [w, σ]
  pipeMaps (shiftInput s) (pairMaps retain (positions s))

def evaluated (s : ShiftEnclosure.Layout) :
    TensorMap (Args s) [Data s, R0, Vec 3, Vec 3, Vec 3, Vec 3, R0] :=
  let retain : TensorMap (Args s) [Data s, R0] :=
    tensorMap [w, ε, _σ, _y, _z] => yieldTensors [w, ε]
  let left : TensorMap [ShiftEnclosure.Data s, R0, Vec 3, Vec 3, R0]
      [ShiftEnclosure.Data s, Vec s.chart.parameters, R0, Vec 3] :=
    tensorMap [w, σ, y, _yh, _len] =>
      letTensor q : Vec s.chart.parameters := ∑ᵀ (i) over [] => 0;
      yieldTensors [w, q, σ, y]
  let right : TensorMap [ShiftEnclosure.Data s, R0, Vec 3, Vec 3, R0]
      [ShiftEnclosure.Data s, Vec s.chart.parameters, R0, Vec 3] :=
    tensorMap [w, σ, _y, yh, _len] =>
      letTensor q : Vec s.chart.parameters := ∑ᵀ (i) over [] => 0;
      yieldTensors [w, q, σ, yh]
  let points : TensorMap [ShiftEnclosure.Data s, R0, Vec 3, Vec 3, R0] [Vec 3, Vec 3, R0] :=
    tensorMap [_w, _σ, y, yh, len] => yieldTensors [y, yh, len]
  pairMaps retain (pipeMaps (positioned s)
    (pairMaps (pipeMaps left (referenceField s)) (pairMaps (pipeMaps right (referenceField s)) points)))

def signedDifference (f g y yh : Slot Γ (Vec 3)) : Step Γ R0 :=
  ∑ᵀ over [f[i] as v, g[i] as w, y[i] as x, yh[i] as z] => (w-v)*(z-x)

def preparePointwise (s : ShiftEnclosure.Layout) :
    TensorMap [Data s, R0, Vec 3, Vec 3, Vec 3, Vec 3, R0] [R0, R0, R0, Vec 3, Vec 3, Vec 3, Vec 3, R0] :=
  tensorMap [w, ε, f, g, y, yh, len] =>
    letTensor strain : R0 := readAt w (strainSlot s);
    letTensor knots : Vec (s.shells+2) := slice w (ShiftEnclosure.offKnot s);
    letTensor heights : Vec (s.shells+2) := slice w (heightOffset s);
    letTensor rr : R0 := normSq y;
    letTensor radius : R0 := ∑ᵀ over [rr] => Expr.sqrt rr;
    letTensor bound : R0 := envelope s.shells heights knots radius;
    yieldTensors [bound, strain, ε, f, g, y, yh, len]

def margins : TensorMap [R0, R0, R0, Vec 3, Vec 3, Vec 3, Vec 3, R0] [R0, R0] :=
  tensorMap [bound, strain, ε, f, g, y, yh, len] =>
    letTensor delta : R0 := distance f g;
    letTensor signed : R0 := signedDifference f g y yh;
    letTensor secant : R0 := ∑ᵀ over [bound, len, delta, ε] => bound*len-Expr.sqrt delta+ε;
    letTensor stretch : R0 := ∑ᵀ over [signed, strain, len, ε] => signed+strain*len^2+ε;
    yieldTensors [secant, stretch]

def pointwise (s : ShiftEnclosure.Layout) :
    TensorMap [Data s, R0, Vec 3, Vec 3, Vec 3, Vec 3, R0] [R0, R0] :=
  pipeMaps (preparePointwise s) margins

def budget (s : ShiftEnclosure.Layout) : TensorMap (Args s) [R0, R0, Vec (s.shells+2), R0, R0] :=
  tensorMap [w, ε, _σ, _y, _z] =>
    letTensor strain : R0 := readAt w (strainSlot s);
    letTensor cubic : R0 := readAt w (cubicSlot s);
    letTensor weight : R0 := readAt w ScalarField.weight.column;
    letTensor modelBound : R0 := readAt w ScalarField.modelFormBound.column;
    letTensor knots : Vec (s.shells+2) := slice w (ShiftEnclosure.offKnot s);
    letTensor heights : Vec (s.shells+2) := slice w (heightOffset s);
    letTensor cost : R0 := mass s.shells 3 knots heights;
    letTensor strainSign : R0 := ∑ᵀ over [strain, ε] => strain+ε;
    letTensor cubicSign : R0 := ∑ᵀ over [cubic, ε] => cubic+ε;
    letTensor heightSign : Vec (s.shells+2) := ∑ᵀ (i) over [heights[i], ε] => heights+ε;
    letTensor normMargin : R0 := ∑ᵀ over [cubic, cost, ε] => cubic^3-cost+ε;
    letTensor sumMargin : R0 := ∑ᵀ over [strain, cubic, weight, modelBound, ε] =>
      modelBound-(strain/weight+2/Expr.sqrt 3*cubic/(2*Expr.sqrt weight))+ε;
    yieldTensors [strainSign, cubicSign, heightSign, normMargin, sumMargin]

/-- Test every time, point and displacement seed for the reference field.
The original shift witness supplies positivity of the common step and
the geometry of the common radial knots. -/
def certificate (s : ShiftEnclosure.Layout) : Certificate (Data s) Tests where
  premise := ⟨[[]], tensorMap [_w, ε, _σ, _y, _z] => yieldTensors [ε]⟩
  conclusion := Region.inter
    ⟨[[], [], [s.shells+2], [], []], budget s⟩
    ⟨[[], []], pipeMaps (evaluated s) (pointwise s)⟩

end AlpogeBuckmaster.Translation.FrozenEnclosure
