import Certificate.ReductionAdjoint
import Certificate.OffsetEnclosurePairs

namespace AlpogeBuckmaster.Translation.ReductionActuatorPairing
open NumericalCertificates RealNode ComplexNode
open private dataMap pull from Certificate.AppendBlock
open private ballProjection from Certificate.OffsetEnclosurePairs
open private liftRefs inputRefs from NumericalCertificates.DSL

abbrev rows (s : ReductionAdjoint.Layout n) := (ReductionAdjoint.enclosure s).base.base
abbrev count (s : ReductionAdjoint.Layout n) := (rows s).rowShift.shift.chart.parameters
abbrev width (s : ReductionAdjoint.Layout n) :=
  ReductionAdjoint.width s + AdjointEnclosure.blockWidth (ReductionAdjoint.enclosure s)
abbrev blockWidth (s : ReductionAdjoint.Layout n) (m : ℕ) := count s * count s * (2 + m)
abbrev Data (s : ReductionAdjoint.Layout n) (m : ℕ) := AppendBlock.Data (width s) (blockWidth s m)
abbrev Tests (s : ReductionAdjoint.Layout n) := ReductionAdjoint.Tests s
abbrev Block (s : ReductionAdjoint.Layout n) (m : ℕ) := Vec (blockWidth s m)
abbrev Sample (s : ReductionAdjoint.Layout n) (m : ℕ) :=
  [ReductionAdjoint.Data s, Block s m, R0, R0, Vec 3]

def adjointInput (s : ReductionAdjoint.Layout n) :
    TensorMap [ReductionAdjoint.Data s] [AdjointCandidate.Data (ReductionAdjoint.enclosure s).base] :=
  (AppendBlock.prefixMap (ReductionAdjoint.width s) (AdjointEnclosure.blockWidth (ReductionAdjoint.enclosure s)))
    |>.pipeMaps (ReductionAdjoint.adjointInput s.base)

def shapeInput (s : ReductionAdjoint.Layout n) :
    TensorMap [ReductionAdjoint.Data s] [ShapeCandidate.Data (rows s)] :=
  (adjointInput s).pipeMaps (AdjointCandidate.baseInput (ReductionAdjoint.enclosure s).base)

def supportInput (s : ReductionAdjoint.Layout n) :
    TensorMap [ReductionAdjoint.Data s] [RowActuators.Data (rows s)] :=
  (shapeInput s).pipeMaps (ShapeCandidate.baseInput (rows s))

def radiusInput (s : ReductionAdjoint.Layout n) : TensorMap [ReductionAdjoint.Data s] [R0] :=
  (supportInput s).pipeMaps (RowActuators.supportLayout (rows s)).radius

def frameInput (s : ReductionAdjoint.Layout n) (i j : Fin (count s)) :
    TensorMap [ReductionAdjoint.Data s] [R0] :=
  ((shapeInput s).pipeMaps (ShapeCandidate.shiftInput (rows s))).pipeMaps (tensorMap [w] =>
    letTensor planes : Frame.Data (count s) := ShiftEnclosure.framePlanes (rows s).rowShift.shift w;
    letTensor frame : Mat (count s) (count s) := Frame.plane planes 0;
    letTensor entry : R0 := ∑ᵀ over [frame[a,b] as f] => δ[a,.integer i.val]*δ[b,.integer j.val]*f;
    yieldTensors [entry])

def offset (s : ReductionAdjoint.Layout n) (m : ℕ) (i j : Fin (count s)) :=
  (j.val * count s + i.val) * (2 + m)

def row (s : ReductionAdjoint.Layout n) (m : ℕ) (i j : Fin (count s)) :
    TensorMap (Sample s m) [CellIntegral.Coeff m,R0,R0] :=
  tensorMap [_a,w,_ε,_t,_y] =>
    letTensor c : CellIntegral.Coeff m := ShiftEnclosure.slice w (offset s m i j + 2);
    letTensor e : R0 := ShiftEnclosure.readAt w (offset s m i j + 1);
    letTensor cap : R0 := ShiftEnclosure.readAt w (offset s m i j);
    yieldTensors [c,e,cap]

def sample (s : ReductionAdjoint.Layout n) (m : ℕ) : TensorMap (Data s m :: Tests s) (Sample s m) :=
  let base := dataMap (AppendBlock.prefixMap (width s) (blockWidth s m)) (Tests s)
  let block := dataMap (AppendBlock.suffixMap (width s) (blockWidth s m)) (Tests s)
  let point : TensorMap (Data s m :: Tests s) [R0,R0,Vec 3] :=
    tensorMap [_w,ε,_r,_z,_v,_q,t,y,_h] =>
      letTensor phase : R0 := ∑ᵀ over [t] => (|t| - |t - 1| + 1) / 2;
      yieldTensors [ε,phase,y]
  (base.pairMaps block).pairMaps point

def ballSample (s : ReductionAdjoint.Layout n) (m : ℕ) : TensorMap (Sample s m) (Sample s m) :=
  let radius := dataMap (radiusInput s) [Block s m,R0,R0,Vec 3]
  let point : TensorMap (Sample s m) [Vec 3] :=
    tensorMap [_base,_block,_ε,_t,y] => yieldTensors [y]
  let keep : TensorMap (Sample s m) [ReductionAdjoint.Data s,Block s m,R0,R0] :=
    tensorMap [base,block,ε,t,_y] => yieldTensors [base,block,ε,t]
  keep.pairMaps ((radius.pairMaps point).pipeMaps ballProjection)

private def fieldPoint (s : ReductionAdjoint.Layout n) (m k : ℕ) :
    TensorMap (Sample s m) [Vec k,R0,Vec 3] :=
  tensorMap [_base,_block,_ε,t,y] =>
    letTensor q : Vec k := ∑ᵀ (_j) over [] => 0;
    yieldTensors [q,t,y]

def actuator (s : ReductionAdjoint.Layout n) (m : ℕ) (i : Fin (count s)) :
    TensorMap (Sample s m) [Vec 3] :=
  let r := RowActuators.supportLayout (rows s)
  let c := r.chart i
  let members := (r.members i).map ProfileField.CompactMember.rep
  let field := dataMap ((supportInput s).pipeMaps (r.field i)) [Block s m,R0,R0,Vec 3]
  (field.pairMaps (fieldPoint s m c.parameters)).pipeMaps (ProfileField.evaluate c members)

private def adjointFieldInput (s : ReductionAdjoint.Layout n) (j : Fin (count s)) :
    let b := (ReductionAdjoint.enclosure s).base
    let a := AdjointCandidate.adjointLayout b
    TensorMap [AdjointCandidate.Data b] [ProfileField.Data a.chart (a.members j)] :=
  let b := (ReductionAdjoint.enclosure s).base
  let a := AdjointCandidate.adjointLayout b
  tensorMap [packed] =>
    letTensor adj : AdjointShape.Data a := AdjointCandidate.adjointView b packed;
    letTensor field : ProfileField.Data a.chart (a.members j) :=
      AdjointShape.fieldView a.chart (a.members j) (a.offset j) adj;
    yieldTensors [field]

def adjoint (s : ReductionAdjoint.Layout n) (m : ℕ) (j : Fin (count s)) :
    TensorMap (Sample s m) [Vec 3] :=
  let a := AdjointEnclosure.adjoints (ReductionAdjoint.enclosure s)
  let field := dataMap ((adjointInput s).pipeMaps (adjointFieldInput s j)) [Block s m,R0,R0,Vec 3]
  (field.pairMaps (fieldPoint s m a.chart.parameters)).pipeMaps (ProfileField.evaluate a.chart (a.members j))

private def pointValue (m : ℕ) :
    TensorMap [CellIntegral.Coeff m,R0,R0,R0] [R0] :=
  let select : TensorMap [CellIntegral.Coeff m,R0,R0,R0] [CellIntegral.Coeff m,R0] :=
    tensorMap [c,_e,_cap,t] => yieldTensors [c,t]
  select.pipeMaps (CellIntegral.value m)

def pointArgs (s : ReductionAdjoint.Layout n) (m : ℕ) (i j : Fin (count s)) :
    TensorMap (Sample s m) [Vec 3,Vec 3,R0,R0,R0] :=
  let rowPoint : TensorMap (Sample s m) [R0] :=
    tensorMap [_base,_block,_ε,t,_y] => yieldTensors [t]
  let model := ((row s m i j).pairMaps rowPoint).pipeMaps (pointValue m)
  let e : TensorMap [CellIntegral.Coeff m,R0,R0] [R0] :=
    tensorMap [_c,e,_cap] => yieldTensors [e]
  let slack : TensorMap (Sample s m) [R0] :=
    tensorMap [_base,_block,ε,_t,_y] => yieldTensors [ε]
  ((actuator s m i).pairMaps (adjoint s m j)).pairMaps (model.pairMaps (((row s m i j).pipeMaps e).pairMaps slack))

def geometry (s : ReductionAdjoint.Layout n) (m : ℕ) (i j : Fin (count s)) :
    TensorMap (Sample s m) [R0,R0] :=
  let base : TensorMap (Sample s m) [ReductionAdjoint.Data s] := .ret (.cons .here .nil)
  base.pipeMaps ((radiusInput s).pairMaps (frameInput s i j))

private def costMoment (m : ℕ) : TensorMap [CellIntegral.Coeff m,R0,R0] [R0] :=
  let select : TensorMap [CellIntegral.Coeff m,R0,R0] [CellIntegral.Coeff m] :=
    tensorMap [c,_e,_cap] => yieldTensors [c]
  select.pipeMaps (CellIntegral.moment m)

def costArgs (s : ReductionAdjoint.Layout n) (m : ℕ) (i j : Fin (count s)) :
    TensorMap (Sample s m) [R0,R0,R0,R0,R0,R0] :=
  let moment := (row s m i j).pipeMaps (costMoment m)
  let ε : TensorMap (Sample s m) [R0] :=
    tensorMap [_base,_block,ε,_t,_y] => yieldTensors [ε]
  let input := (((geometry s m i j).pairMaps moment).pairMaps (row s m i j)).pairMaps ε
  input.pipeMaps (tensorMap [r,g,u,_c,e,cap,ε] => yieldTensors [r,u,g,e,cap,ε])

def pointMap (s : ReductionAdjoint.Layout n) (m : ℕ) (i j : Fin (count s)) :
    TensorMap (Data s m :: Tests s) [R0] :=
  (sample s m).pipeMaps ((ballSample s m).pipeMaps ((pointArgs s m i j).pipeMaps OffsetEnclosure.pairResidual))

def costMap (s : ReductionAdjoint.Layout n) (m : ℕ) (i j : Fin (count s)) :
    TensorMap (Data s m :: Tests s) [R0] :=
  (sample s m).pipeMaps ((costArgs s m i j).pipeMaps OffsetEnclosure.pairBudget)

def pointCheck (s : ReductionAdjoint.Layout n) (m : ℕ) (i j : Fin (count s)) : Region (Data s m) (Tests s) :=
  ⟨[[]], pointMap s m i j⟩

def costCheck (s : ReductionAdjoint.Layout n) (m : ℕ) (i j : Fin (count s)) : Region (Data s m) (Tests s) :=
  ⟨[[]], costMap s m i j⟩

def indices (s : ReductionAdjoint.Layout n) : List (Fin (count s) × Fin (count s)) :=
  ((List.finRange (count s)).filter (rows s).rowShift.shift.adjoint).flatMap fun j =>
    (List.finRange (count s)).map fun i => (i,j)

def pairingChecks (s : ReductionAdjoint.Layout n) (m : ℕ) : Region (Data s m) (Tests s) :=
  (indices s).foldr
    (fun (i,j) rest => ((pointCheck s m i j).inter (costCheck s m i j)).inter rest) ⟨[],.ret .nil⟩

/-- Compare each compact actuator against each selected adjoint, read the
time polynomial's exact moment, and charge its error on the support ball. -/
def extend (s : ReductionAdjoint.Layout n) (m : ℕ)
    (base : Certificate (ReductionAdjoint.Data s) (Tests s)) : Certificate (Data s m) (Tests s) :=
  let args := AppendBlock.baseArgs (width s) (blockWidth s m) (Tests s)
  ⟨pull args base.premise, (pull args base.conclusion).inter (pairingChecks s m)⟩

abbrev ParentData (s : ReductionAdjoint.Layout n) (m a : ℕ) := AppendBlock.Data a (blockWidth s m)

/-- Pairing checks may read the reduction witness through a wider parent's
view. Their polynomial suffix is still read directly from the new witness. -/
def pairingInput (s : ReductionAdjoint.Layout n) (m : ℕ)
    (view : TensorMap [CVec a] [ReductionAdjoint.Data s]) :
    TensorMap [ParentData s m a] [Data s m] :=
  let head := (AppendBlock.prefixMap a (blockWidth s m)).pipeMaps view
  let suffix := AppendBlock.suffixMap a (blockWidth s m)
  (head.pairMaps suffix).pipeMaps (AdjointEnclosure.pack (width s) (blockWidth s m))

def pairingArgs (s : ReductionAdjoint.Layout n) (m : ℕ)
    (view : TensorMap [CVec a] [ReductionAdjoint.Data s]) :
    TensorMap (ParentData s m a :: Tests s) (Data s m :: Tests s) :=
  (dataMap (pairingInput s m view) (Tests s)).pairMaps (.ret (liftRefs _ (inputRefs (Tests s))))

def extendOn (s : ReductionAdjoint.Layout n) (m : ℕ)
    (view : TensorMap [CVec a] [ReductionAdjoint.Data s]) (base : Certificate (CVec a) (Tests s)) :
    Certificate (ParentData s m a) (Tests s) :=
  let args := AppendBlock.baseArgs a (blockWidth s m) (Tests s)
  ⟨pull args base.premise, (pull args base.conclusion).inter (pull (pairingArgs s m view) (pairingChecks s m))⟩

end AlpogeBuckmaster.Translation.ReductionActuatorPairing
