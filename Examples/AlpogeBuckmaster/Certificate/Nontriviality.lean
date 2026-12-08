import Certificate.ShiftEnclosure

namespace AlpogeBuckmaster.Translation.Nontriviality

open NumericalCertificates RealNode ShiftEnclosure

/-- Ball centre, radius, time endpoints, and lower and upper secant bounds. -/
abbrev Bounds := Vec 8

abbrev Inputs (s : Layout) := Bounds :: Data s :: Tests s

private abbrev Query (s : Layout) := [Data s, Vec s.chart.parameters, R0, Vec 3]

def baseArgs (s : Layout) : TensorMap (Inputs s) (Data s :: Tests s) :=
  tensorMap [_b,w,ε,z,σ,y,h] => yieldTensors [w,ε,z,σ,y,h]

def directionalArgs (s : Layout) : TensorMap (Inputs s) (Data s :: Tests s) :=
  tensorMap [_b,w,ε,z,σ,y,h] =>
    letTensor first : R0 := readAt h 0;
    letTensor axis : Vec 3 := ∑ᵀ (i) over [first] => δ[i,0] * first;
    yieldTensors [w,ε,z,σ,y,axis]

private abbrev Samples (s : Layout) := [Vec s.chart.parameters, Data s, R0, Vec 3, Vec 3, R0]

def sampleArgs (s : Layout) : TensorMap (Data s :: Tests s) (Samples s) :=
  let keep : TensorMap (Data s :: Tests s) [Data s,R0] :=
    tensorMap [w,_ε,_z,σ,_y,_h] => yieldTensors [w,σ]
  (domain s).pairMaps (keep.pairMaps (positions s))

def sampleLeft (s : Layout) : TensorMap (Samples s) (Query s) :=
  tensorMap [q,w,σ,y,_endpt,_len] => yieldTensors [w,q,σ,y]

def sampleRight (s : Layout) : TensorMap (Samples s) (Query s) :=
  tensorMap [q,w,σ,_y,endpt,_len] => yieldTensors [w,q,σ,endpt]

def sampleData (s : Layout) : TensorMap (Samples s) [Vec 3,R0] :=
  tensorMap [_q,_w,_σ,y,_endpt,len] => yieldTensors [y,len]

def fieldSamples (s : Layout) : TensorMap (Data s :: Tests s) [Vec 3,Vec 3,Vec 3,R0] :=
  (sampleArgs s).pipeMaps
    (((sampleLeft s).pipeMaps (familyField s)).pairMaps
      (((sampleRight s).pipeMaps (familyField s)).pairMaps (sampleData s)))

def secantLengths : TensorMap [Vec 3,Vec 3,Vec 3,R0] [R0,R0,R0] :=
  tensorMap [base,finish,y,len] =>
    letTensor sq : R0 := distance base finish;
    letTensor rSq : R0 := normSq y;
    letTensor difference : R0 := ∑ᵀ over [sq] => Expr.sqrt sq;
    letTensor radius : R0 := ∑ᵀ over [rSq] => Expr.sqrt rSq;
    yieldTensors [difference,radius,len]

def secants (s : Layout) : TensorMap (Data s :: Tests s) [R0,R0,R0] :=
  (fieldSamples s).pipeMaps secantLengths

def upperArgs (s : Layout) : TensorMap (Inputs s) [R0,R0] :=
  tensorMap [b,_w,ε,_z,_σ,_y,_h] =>
    letTensor budget : R0 := readAt b 7;
    yieldTensors [budget,ε]

def upperResidual : TensorMap [R0,R0,R0,R0,R0] [R0] :=
  tensorMap [difference,r,len,budget,ε] =>
    letTensor margin : R0 := ∑ᵀ over [difference,r,len,budget,ε] =>
      budget * len / (1+r^2) - difference + ε;
    yieldTensors [margin]

/-- A uniform secant cap, whose square has a finite spatial integral. -/
def upper (s : Layout) : TensorMap (Inputs s) [R0] :=
  (((baseArgs s).pipeMaps (secants s)).pairMaps (upperArgs s)).pipeMaps upperResidual

def lowerArgs (s : Layout) : TensorMap (Inputs s) [R0,R0] :=
  tensorMap [b,_w,ε,_z,_σ,_y,_h] =>
    letTensor budget : R0 := readAt b 6;
    yieldTensors [budget,ε]

def lowerResidual : TensorMap [R0,R0,R0,R0,R0] [R0] :=
  tensorMap [difference,_r,len,budget,ε] =>
    letTensor margin : R0 := ∑ᵀ over [difference,len,budget,ε] =>
      difference - budget * len + ε;
    yieldTensors [margin]

def lowerDomainArgs (s : Layout) : TensorMap (Inputs s) [Bounds,R0,Vec 3] :=
  tensorMap [b,_w,_ε,_z,σ,y,_h] => yieldTensors [b,σ,y]

def lowerDomainResidual : TensorMap [Bounds,R0,Vec 3] [R0,R0,R0] :=
  tensorMap [b,σ,y] =>
    letTensor centre : Vec 3 := slice b 0;
    letTensor radius : R0 := readAt b 3;
    letTensor a : R0 := readAt b 4;
    letTensor c : R0 := readAt b 5;
    letTensor sq : R0 := distance centre y;
    letTensor inside : R0 := ∑ᵀ over [radius,sq] => radius^2-sq;
    letTensor after : R0 := ∑ᵀ over [σ,a] => σ-a;
    letTensor before : R0 := ∑ᵀ over [c,σ] => c-σ;
    yieldTensors [inside,after,before]

/-- The three strict margins restrict the lower secant test to the open
time interval and ball of the witness. -/
def lowerDomain (s : Layout) : TensorMap (Inputs s) [R0,R0,R0] :=
  (lowerDomainArgs s).pipeMaps lowerDomainResidual

/-- The direction is the first Cartesian basis vector. -/
def lower (s : Layout) : TensorMap (Inputs s) [R0] :=
  (((directionalArgs s).pipeMaps (secants s)).pairMaps (lowerArgs s)).pipeMaps lowerResidual

def budgetArgs (s : Layout) : TensorMap (Inputs s) [R0,R0,R0,R0,R0,R0,R0,R0] :=
  tensorMap [b,w,ε,_z,_σ,_y,_h] =>
    letTensor r : R0 := readAt b 3;
    letTensor a : R0 := readAt b 4;
    letTensor c : R0 := readAt b 5;
    letTensor l : R0 := readAt b 6;
    letTensor u : R0 := readAt b 7;
    letTensor size : R0 := readAt w ScalarField.sizeBound.column;
    letTensor weight : R0 := readAt w ScalarField.weight.column;
    yieldTensors [r,a,c,l,u,size,weight,ε]

def budgetResidual : TensorMap [R0,R0,R0,R0,R0,R0,R0,R0] [R0,R0,R0,R0,R0,R0,R0] :=
  tensorMap [r,a,c,l,u,size,weight,ε] =>
    letTensor left : R0 := ∑ᵀ over [a,ε] => a+ε;
    letTensor right : R0 := ∑ᵀ over [c,ε] => 1-c+ε;
    letTensor duration : R0 := ∑ᵀ over [a,c] => c-a;
    letTensor comparison : R0 := ∑ᵀ over [r,duration,l,size,weight] =>
      4*Expr.pi*r^3*duration*l^2/3 - 4*size^2/weight;
    yieldTensors [r,left,right,duration,l,u,comparison]

/-- The strict comparison uses the shared size and weight columns and the
volume of the tested ball times the length of its time interval. -/
def budgets (s : Layout) : TensorMap (Inputs s) [R0,R0,R0,R0,R0,R0,R0] :=
  (budgetArgs s).pipeMaps budgetResidual


def zeroSlack (s : Layout) : TensorMap (Inputs s) (Inputs s) :=
  tensorMap [b,w,_ε,z,σ,y,h] =>
    letTensor zero : R0 := ∑ᵀ over [] => 0;
    yieldTensors [b,w,zero,z,σ,y,h]

def slack (s : Layout) : TensorMap (Inputs s) [R0] :=
  tensorMap [_b,_w,ε,_z,_σ,_y,_h] => yieldTensors [ε]

def positivePart (a : Slot Γ R0) : Step Γ R0 :=
  ∑ᵀ over [a] => (a + Expr.sqrt (a^2)) / 2

def gateFactors : TensorMap [R0,R0,R0,R0,R0] [R0,R0,R0,R0,R0] :=
  tensorMap [ball,after,before,margin,ε] =>
    letTensor a : R0 := positivePart ball;
    letTensor b : R0 := positivePart after;
    letTensor c : R0 := positivePart before;
    yieldTensors [a,b,c,margin,ε]

def gateProduct : TensorMap [R0,R0,R0,R0,R0] [R0] :=
  tensorMap [a,b,c,margin,ε] =>
    letTensor check : R0 := ∑ᵀ over [a,b,c,margin,ε] => a * b * c * margin + ε;
    yieldTensors [check]

def gatedResidual : TensorMap [R0,R0,R0,R0,R0] [R0] := gateFactors.pipeMaps gateProduct

/-- The three positive parts make the lower comparison disappear outside the
tested spacetime slice, while leaving the upper comparison global. -/
def gatedLower (s : Layout) : TensorMap (Inputs s) [R0] :=
  ((lowerDomain s).pairMaps (((zeroSlack s).pipeMaps (lower s)).pairMaps (slack s))).pipeMaps gatedResidual

/-- Attach the three tests to a larger certificate using unchanged query inputs. -/
def blockCheck (s : Layout) (project : TensorMap (P :: ts) (Inputs s)) : Region P ts :=
  Region.inter ⟨[[],[],[],[],[],[],[]], project.pipeMaps (budgets s)⟩
    (Region.inter ⟨[[]], project.pipeMaps (upper s)⟩ ⟨[[]], project.pipeMaps (gatedLower s)⟩)

end AlpogeBuckmaster.Translation.Nontriviality
