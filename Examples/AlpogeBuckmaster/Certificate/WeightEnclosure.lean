import Certificate.JoinedScalar
import Certificate.CellRows

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode
open TensorMap (pipeMaps)

abbrev Label := ℤ × ℤ
abbrev Tests := [R0]

structure ScalarBlock (width : ℕ) where
  radial : ℕ
  upper : ℕ
  lower : ℕ
  radialDegree : ℕ
  upperDegree : ℕ
  lowerDegree : ℕ
  offset : ℕ
  fits : offset + ((JoinedScalar.Packed radial upper lower radialDegree upperDegree lowerDegree).shape.head!) ≤ width

abbrev ScalarBlock.Data (s : ScalarBlock width) :=
  JoinedScalar.Packed s.radial s.upper s.lower s.radialDegree s.upperDegree s.lowerDegree

def ScalarBlock.certificate (s : ScalarBlock width) (order : ℕ) :
    Certificate s.Data Tests :=
  JoinedScalar.certificate s.radial s.upper s.lower s.radialDegree s.upperDegree s.lowerDegree order

structure StepBlock (width : ℕ) where
  radial : ℕ
  transverse : ℕ
  decay : ℤ
  offset : ℕ
  fits : offset + (radial+1) + (transverse+1) + 2*radial*transverse ≤ width

structure EpsLayout (width : ℕ) where
  modeList : List Label
  weight : ScalarBlock width
  share1 : StepBlock width
  share2 : StepBlock width
  len : StepBlock width
  t0 : StepBlock width
  t1 : StepBlock width
  t2 : StepBlock width
  t3 : StepBlock width
  scale : StepBlock width

def EpsLayout.steps (s : EpsLayout width) : List (StepBlock width) :=
  [s.share1,s.share2,s.len,s.t0,s.t1,s.t2,s.t3,s.scale]

def EpsLayout.modes (s : EpsLayout width) : Finset Label := s.modeList.toFinset

structure MuLayout (width : ℕ) where
  modeList : List Label
  weight : ScalarBlock width
  share : StepBlock width
  t4 : StepBlock width
  eta : Fin width

def MuLayout.modes (s : MuLayout width) : Finset Label := s.modeList.toFinset

structure Layout (width classes epsCount muCount : ℕ) where
  length : Fin width
  coreRadius : Fin width
  chartEps : Fin width
  azimuthOrder : ℕ
  centralRadius : Fin width
  coercivity : Fin width
  cMu : Fin width
  defaultClass : Fin classes
  classTable : List (Label × Fin classes)
  strain : Fin classes → ScalarBlock width
  vorticity : Fin classes → ScalarBlock width
  eps : Fin epsCount → EpsLayout width
  mu : Fin muCount → MuLayout width

/- The default class gives a value for every mode outside the finite table.
Only one lookup is needed for either member of a pair of opposite labels. -/
def labelRepresentative (i : Label) : Label :=
  if i.1 < 0 ∨ (i.1 = 0 ∧ i.2 < 0) then -i else i

def Layout.classOf (s : Layout width classes e m) (i : Label) : Fin classes :=
  ((s.classTable.find? fun p => p.1 == labelRepresentative i).map Prod.snd).getD s.defaultClass

def complexSlice (w : Slot Γ (CVec width)) (offset : ℕ) : Step Γ (CVec count) :=
  ∑ᵀ (i) over [w[j] as z] => δ[j, .integer offset+i] * z

def scalarArgs (s : ScalarBlock width) : TensorMap [CVec width,R0] [s.Data,R0] :=
  tensorMap [w,ε] =>
    letTensor block : s.Data := complexSlice w s.offset;
    yieldTensors [block,ε]

def scalarCheck (s : ScalarBlock width) (order : ℕ) : Region (CVec width) Tests :=
  let r := (s.certificate order).conclusion
  ⟨r.shapes,pipeMaps (scalarArgs s) r.residuals⟩

abbrev StepBlock.Tables (s : StepBlock width) :=
  [Vec (s.radial+1),Vec (s.transverse+1),Mat s.radial s.transverse,Mat s.radial s.transverse]

def stepEntries (w : Slot Γ (CVec width)) (offset : ℕ) : Step Γ (Mat nt nx) :=
  ∑ᵀ (i,j) over [w[h] as z] => δ[h, .integer offset+i*.integer nx+j] * z.re

def stepArgs (s : StepBlock width) : TensorMap [CVec width,R0] (s.Tables ++ [R0]) :=
  tensorMap [w,ε] =>
    letTensor t : Vec (s.radial+1) := JoinedScalar.knots w s.offset s.radial;
    letTensor x : Vec (s.transverse+1) := JoinedScalar.knots w (s.offset+s.radial+1) s.transverse;
    letTensor u : Mat s.radial s.transverse :=
      stepEntries w (s.offset+(s.radial+1)+(s.transverse+1));
    letTensor l : Mat s.radial s.transverse :=
      stepEntries w (s.offset+(s.radial+1)+(s.transverse+1)+s.radial*s.transverse);
    yieldTensors [t,x,u,l,ε]

def stepRadial (s : StepBlock width) : Region (CVec width) Tests :=
  JoinedScalar.axisCheck (pipeMaps (stepArgs s) (tensorMap [t,_x,_u,_l,ε] => yieldTensors [t,ε]))

def stepTransverse (s : StepBlock width) : Region (CVec width) Tests :=
  JoinedScalar.axisCheck (pipeMaps (stepArgs s) (tensorMap [_t,x,_u,_l,ε] => yieldTensors [x,ε]))

def stepRows (s : StepBlock width) : Region (CVec width) Tests :=
  ⟨[[s.radial,s.transverse],[s.radial,s.transverse]],pipeMaps (stepArgs s)
    (tensorMap [_t,_x,u,l,_ε] => yieldTensors [u,l])⟩

def stepCheck (s : StepBlock width) : Region (CVec width) Tests :=
  (stepRadial s).inter ((stepTransverse s).inter (stepRows s))

def chartCheck (s : Layout width c e m) : Region (CVec width) Tests :=
  ⟨[[],[],[],[],[],[],[],[],[],[]],tensorMap [w,_ε] =>
    letTensor L : R0 := CellRows.endpoint w s.length;
    letTensor rc : R0 := CellRows.endpoint w s.coreRadius;
    letTensor eps : R0 := CellRows.endpoint w s.chartEps;
    letTensor cap : R0 := ∑ᵀ over [eps] => 1/8-eps;
    letTensor azimuth : R0 := ∑ᵀ over [] => Expr.toReal (.integer s.azimuthOrder);
    letTensor central : R0 := CellRows.endpoint w s.centralRadius;
    letTensor coercivity : R0 := CellRows.endpoint w s.coercivity;
    letTensor cMu : R0 := CellRows.endpoint w s.cMu;
    letTensor cOne : R0 := ∑ᵀ over [coercivity] => 1-coercivity;
    letTensor muOne : R0 := ∑ᵀ over [cMu] => 1-cMu;
    yieldTensors [L,rc,eps,cap,azimuth,central,coercivity,cOne,cMu,muOne]⟩

def etaCheck (s : MuLayout width) : Region (CVec width) Tests :=
  ⟨[[]],tensorMap [w,_ε] =>
    letTensor eta : R0 := CellRows.endpoint w s.eta;
    yieldTensors [eta]⟩

def Layout.checks (s : Layout width classes epsCount muCount) : List (Region (CVec width) Tests) :=
  chartCheck s :: (
    (List.finRange classes).flatMap (fun i => [scalarCheck (s.strain i) 2,scalarCheck (s.vorticity i) 2]) ++
    (List.finRange epsCount).flatMap (fun i =>
      scalarCheck (s.eps i).weight 0 :: (s.eps i).steps.map stepCheck) ++
    (List.finRange muCount).flatMap (fun i =>
      [scalarCheck (s.mu i).weight 0,etaCheck (s.mu i),stepCheck (s.mu i).share,stepCheck (s.mu i).t4]))

/-- The polynomial and step data of every weight share one finite candidate. -/
def certificate (s : Layout width classes epsCount muCount) : Certificate (CVec width) Tests where
  premise := ⟨[[]],tensorMap [_w,ε] => yieldTensors [ε]⟩
  conclusion := s.checks.foldr Region.inter ⟨[],tensorMap [_w,_ε] => yieldTensors []⟩

end AlpogeBuckmaster.Translation.WeightEnclosure
