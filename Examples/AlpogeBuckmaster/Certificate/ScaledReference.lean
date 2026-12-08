import Certificate.ScaledJet
import Certificate.ProfileField
import Certificate.ShiftEnclosure

namespace AlpogeBuckmaster.Translation.ScaledReference
open NumericalCertificates RealNode
open ProfileField (Chart Member)
open JetSpline (Axis)

abbrev AxisWidth (a : Axis) := a.cells+1+a.bubbles
abbrev Extras (t x : Axis) := Vec (AxisWidth t + AxisWidth x)

abbrev JetInputs (t x : Axis) := [JetSpline.Data t x, JetSpline.Data t x, Extras t x, R0]

def conversionInputs (t x : Axis) : TensorMap (JetInputs t x) (ScaledJet.Input t x) :=
  tensorMap [_ordinary,scaled,e,_ε] =>
    letTensor tk : Vec (t.cells+1) := JetSpline.knots t 0 scaled;
    letTensor tl : Vec (t.cells+1) := ShiftEnclosure.slice e 0;
    letTensor tb : Vec t.bubbles := ShiftEnclosure.slice e (t.cells+1);
    letTensor xk : Vec (x.cells+1) := JetSpline.knots x (t.cells+1) scaled;
    letTensor xl : Vec (x.cells+1) := ShiftEnclosure.slice e (AxisWidth t);
    letTensor xb : Vec x.bubbles := ShiftEnclosure.slice e (AxisWidth t+x.cells+1);
    letTensor c : ScaledJet.Coefficients t x := JetSpline.coefficients t x scaled;
    yieldTensors [tk,tl,tb,xk,xl,xb,c]

abbrev Observations (t x : Axis) :=
  [Vec (t.cells+1),Vec (x.cells+1),Vec (t.cells+1),Vec (x.cells+1),Vec (x.cells+1),ScaledJet.Coefficients t x,R0]

def observations (t x : Axis) : TensorMap (JetInputs t x) (Observations t x) :=
  tensorMap [ordinary,scaled,e,ε] =>
    letTensor ot : Vec (t.cells+1) := JetSpline.knots t 0 ordinary;
    letTensor ox : Vec (x.cells+1) := JetSpline.knots x (t.cells+1) ordinary;
    letTensor st : Vec (t.cells+1) := JetSpline.knots t 0 scaled;
    letTensor sx : Vec (x.cells+1) := JetSpline.knots x (t.cells+1) scaled;
    letTensor scale : Vec (x.cells+1) := ShiftEnclosure.slice e (AxisWidth t);
    letTensor c : ScaledJet.Coefficients t x := JetSpline.coefficients t x ordinary;
    yieldTensors [ot,ox,st,sx,scale,c,ε]

def vectorMargin (a b : Slot Γ (Vec n)) (ε : Slot Γ R0) : Step Γ (Vec n) :=
  ∑ᵀ (i) over [a[i] as u,b[i] as v,ε] => ε - |u-v|

def scalesMargin (scale : Slot Γ (Vec (n+1))) (ε : Slot Γ R0) (symmetric : Bool) : Step Γ (Vec (n+1)) :=
  ∑ᵀ (i) over [scale[i] as v,scale[j] as w,ε] =>
    δ[j,.integer n-i] * (if symmetric then ε-|v-w| else ε)

def coefficientMargin (a b : Slot Γ (ScaledJet.Coefficients t x)) (ε : Slot Γ R0) :
    Step Γ (Mat t.width x.width) :=
  ∑ᵀ (i,j) over [a[i,j] as u,b[i,j] as v,ε] => ε - |u-v|

def compare (t x : Axis) (symmetric : Bool) :
    TensorMap (Observations t x ++ [ScaledJet.Coefficients t x])
      [Vec (t.cells+1),Vec (x.cells+1),Vec (x.cells+1),Mat t.width x.width] :=
  tensorMap [ot,ox,st,sx,scale,c,ε,converted] =>
    letTensor tm : Vec (t.cells+1) := vectorMargin ot st ε;
    letTensor xm : Vec (x.cells+1) := vectorMargin ox sx ε;
    letTensor sm : Vec (x.cells+1) := scalesMargin scale ε symmetric;
    letTensor cm : Mat t.width x.width := coefficientMargin c converted ε;
    yieldTensors [tm,xm,sm,cm]

def jetRegion (t x : Axis) (symmetric : Bool) :
    Region (JetSpline.Data t x) [JetSpline.Data t x,Extras t x,R0] :=
  ⟨[[t.cells+1],[x.cells+1],[x.cells+1],[t.width,x.width]],
    ((observations t x).pairMaps ((conversionInputs t x).pipeMaps (ScaledJet.convert t x))).pipeMaps
      (compare t x symmetric)⟩

def grid : Member → ProfileKey.MeshLayout
  | .nonaxis g .. | .axis g .. => g

def symmetric : Member → Bool
  | .nonaxis _ k .. => decide (2*k.timeLabel = k.azimuth ∧ k.phaseIndex = 0)
  | .axis .. => true

def isAxis : Member → Bool
  | .axis .. => true
  | .nonaxis .. => false

abbrev FirstExtras (r : Member) := Extras (grid r).radialT (grid r).radialX
abbrev SecondExtras (r : Member) := Extras (grid r).polarT (grid r).polarX
def extraWidth (r : Member) := (FirstExtras r).shape.head! + (SecondExtras r).shape.head!

abbrev Data (c : Chart) (rs : List Member) :=
  Vec ((ProfileField.Data c rs).shape.head! + (rs.map extraWidth).sum)

def memberJetInputs (c : Chart) (r : Member) (t x : Axis) (jetOffset extraOffset : ℕ) :
    TensorMap [r.localData c,r.localData c,Vec n,R0] (JetInputs t x) :=
  tensorMap [o,s,e,ε] =>
    letTensor ordinary : JetSpline.Data t x := ShiftEnclosure.slice o jetOffset;
    letTensor scaled : JetSpline.Data t x := ShiftEnclosure.slice s jetOffset;
    letTensor extra : Extras t x := ShiftEnclosure.slice e extraOffset;
    yieldTensors [ordinary,scaled,extra,ε]

def jetOnMember (c : Chart) (r : Member) (t x : Axis) (jetOffset extraOffset : ℕ) :
    Region (r.localData c) [r.localData c,Vec n,R0] :=
  let test := jetRegion t x (symmetric r)
  ⟨test.shapes, (memberJetInputs c r t x jetOffset extraOffset).pipeMaps test.residuals⟩

def axisCoefMargin (c : Chart) (r : Member) (offset : ℕ) :
    Region (r.localData c) [r.localData c,Vec n,R0] :=
  ⟨[[2]], tensorMap [o,s,_e,ε] =>
    letTensor ordinary : Vec 2 := ShiftEnclosure.slice o offset;
    letTensor scaled : Vec 2 := ShiftEnclosure.slice s offset;
    letTensor m : Vec 2 := vectorMargin ordinary scaled ε;
    yieldTensors [m]⟩

def memberRegion (c : Chart) (r : Member) (extraOffset : ℕ) : Region (r.localData c) [r.localData c,Vec n,R0] :=
  let g := grid r
  let base := ProfileField.header c
  let second := base + (JetSpline.Data g.radialT g.radialX).shape.head!
  let jets : Region (r.localData c) [r.localData c,Vec n,R0] := (jetOnMember c r g.radialT g.radialX base extraOffset).inter
    (jetOnMember c r g.polarT g.polarX second (extraOffset + (FirstExtras r).shape.head!))
  if isAxis r then jets.inter (axisCoefMargin c r (second + (JetSpline.Data g.polarT g.polarX).shape.head!))
  else jets

def memberInputs (c : Chart) (r : Member) (offset : ℕ) :
    TensorMap [Vec m,Vec m,Vec n,R0] [r.localData c,r.localData c,Vec n,R0] :=
  tensorMap [o,s,e,ε] =>
    letTensor ordinary : r.localData c := ProfileField.gather c r offset o;
    letTensor scaled : r.localData c := ProfileField.gather c r offset s;
    yieldTensors [ordinary,scaled,e,ε]

def checksFrom (c : Chart) (m n offset extraOffset : ℕ) : List Member → Region (Vec m) [Vec m,Vec n,R0]
  | [] => ⟨[], .ret .nil⟩
  | r::rs =>
    let check := memberRegion (n := n) c r extraOffset
    let localCheck : Region (Vec m) [Vec m,Vec n,R0] :=
      ⟨check.shapes, (memberInputs c r offset).pipeMaps check.residuals⟩
    localCheck.inter (checksFrom c m n (offset+r.width) (extraOffset+extraWidth r) rs)

/-- The main parameter is the existing ordinary reference table. The scaled
suffix begins with the coefficient-value representatives in the same layout. -/
def region (c : Chart) (rs : List Member) : Region (ProfileField.Data c rs) [Data c rs,R0] :=
  let values := (ProfileField.certificate c rs).conclusion
  let valueArgs : TensorMap [ProfileField.Data c rs,Data c rs,R0] [ProfileField.Data c rs,R0] :=
    tensorMap [_o,s,ε] =>
      letTensor table : ProfileField.Data c rs := ShiftEnclosure.slice s 0;
      yieldTensors [table,ε]
  let v : Region (ProfileField.Data c rs) [Data c rs,R0] :=
    ⟨values.shapes, valueArgs.pipeMaps values.residuals⟩
  let models := checksFrom c (ProfileField.Data c rs).shape.head! (Data c rs).shape.head!
    (ProfileField.common c) (ProfileField.Data c rs).shape.head! rs
  let modelArgs : TensorMap [ProfileField.Data c rs,Data c rs,R0]
      [ProfileField.Data c rs,ProfileField.Data c rs,Data c rs,R0] :=
    tensorMap [o,s,ε] =>
      letTensor table : ProfileField.Data c rs := ShiftEnclosure.slice s 0;
      yieldTensors [o,table,s,ε]
  v.inter ⟨models.shapes, modelArgs.pipeMaps models.residuals⟩

end AlpogeBuckmaster.Translation.ScaledReference
