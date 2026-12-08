import Certificate.OffsetEnclosureCandidate

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates RealNode
open InstantiationCandidate (Layout)
open private dataMap from Certificate.AppendBlock

private def frameTable (s : Layout n) :
    TensorMap [ReductionCandidate.Data s] [Mat (count s) (count s)] :=
  (shiftInput s).pipeMaps <| tensorMap [w] =>
    letTensor planes : Frame.Data (count s) := ShiftEnclosure.framePlanes (shiftLayout s) w;
    letTensor frame : Mat (count s) (count s) := Frame.plane planes 0;
    yieldTensors [frame]

private def multiplierRow (s : Layout n) (off : ℕ) :
    TensorMap [ReductionCandidate.Data s] [Vec (count s)] :=
  (AppendBlock.suffixMap (ReductionCandidate.width s) (ReductionCandidate.linksWidth s)).pipeMaps <|
    tensorMap [w] =>
      letTensor row : Vec (count s) := ShiftEnclosure.slice w off;
      yieldTensors [row]

private def frameDot (k : ℕ) (j : Fin k) : TensorMap [Mat k k,Vec k] [R0] :=
  tensorMap [frame,multiplier] =>
    letTensor v : R0 := ∑ᵀ over [frame[i,l] as f,multiplier[i] as u] => δ[l,.integer j.val]*f*u;
    yieldTensors [v]

private def frameMultiplier (s : Layout n) (m : ℕ) (j : Fin (count s)) (off : ℕ) :
    TensorMap (Sample s m) [R0] :=
  let base : TensorMap (Sample s m) [ReductionCandidate.Data s] := .ret (.cons .here .nil)
  (base.pipeMaps ((frameTable s).pairMaps (multiplierRow s off))).pipeMaps (frameDot (count s) j)

/-- Contract the shared frame with the same affine multiplier row used by
the reduction links. Quadratic coefficients have no frame term. -/
def frameCoefficient (s : Layout n) (m : ℕ) (j : Fin (count s)) :
    Coefficient (count s) → TensorMap (Sample s m) [R0]
  | .centre => frameMultiplier s m j 0
  | .linear i => frameMultiplier s m j (count s+i.val*count s)
  | .quadratic _ _ => tensorMap [_base,_block,_ε,_q,_t,_y] =>
      letTensor zero : R0 := ∑ᵀ over [] => 0;
      yieldTensors [zero]

/-- The model polynomial, proposal, allowance and model error come from a
single packed coefficient row. -/
def pairingRow (s : Layout n) (m : ℕ) (j : Fin (count s)) (a : Coefficient (count s)) :
    TensorMap (Sample s m) [CellIntegral.Coeff m,R0,R0,R0] :=
  tensorMap [_base,block,_ε,_q,_t,_y] =>
    letTensor value : R0 := ShiftEnclosure.readAt block (pairingOffset m j a);
    letTensor charge : R0 := ShiftEnclosure.readAt block (pairingOffset m j a+1);
    letTensor error : R0 := ShiftEnclosure.readAt block (pairingOffset m j a+2);
    letTensor polynomial : CellIntegral.Coeff m := ShiftEnclosure.slice block (pairingOffset m j a+3);
    yieldTensors [polynomial,value,charge,error]

def pairingGeometry (s : Layout n) (m : ℕ) : TensorMap (Sample s m) [R0,R0,R0] :=
  let radius := dataMap (radiusInput s) (SampleTests s m)
  let point : TensorMap (Sample s m) [R0,R0] :=
    tensorMap [_base,_block,ε,_q,t,_y] => yieldTensors [t,ε]
  radius.pairMaps point

private def ballScale (r ySq : Slot Γ R0) : Step Γ R0 :=
  ∑ᵀ over [r,ySq] => r / ((r+Expr.sqrt ySq+|r-Expr.sqrt ySq|)/2)

private def ballProjection : TensorMap [R0, Vec 3] [Vec 3] :=
  tensorMap [r,y] =>
    letTensor ySq : R0 := ShiftEnclosure.normSq y;
    letTensor scale : R0 := ballScale r ySq;
    letTensor point : Vec 3 := ∑ᵀ (j) over [scale,y[j] as x] => scale*x;
    yieldTensors [point]

private def unitTime (t : Slot Γ R0) : Step Γ R0 :=
  ∑ᵀ over [t] => (|t| - |t-1| + 1) / 2

/-- Project the sample to the unit time interval and closed matching ball. -/
def ballSample (s : Layout n) (m : ℕ) : TensorMap (Sample s m) (Sample s m) :=
  let radius := dataMap (radiusInput s) (SampleTests s m)
  let position : TensorMap (Sample s m) [Vec 3] :=
    tensorMap [_base,_block,_ε,_q,_t,y] => yieldTensors [y]
  let keep : TensorMap (Sample s m) [ReductionCandidate.Data s,Block s m,R0,Vec (count s),R0] :=
    tensorMap [base,block,ε,q,t,_y] =>
      letTensor time : R0 := unitTime t;
      yieldTensors [base,block,ε,q,time]
  keep.pairMaps ((radius.pairMaps position).pipeMaps ballProjection)

abbrev FieldInputs (s : Layout n) := [ReductionCandidate.Data s, Vec (count s), R0, Vec 3]

private def fieldView (s : Layout n) (m : ℕ) (field : TensorMap (FieldInputs s) [Vec 3]) :
    TensorMap (Sample s m) [Vec 3] :=
  let input : TensorMap (Sample s m) (FieldInputs s) :=
    tensorMap [base,_block,_ε,q,t,y] => yieldTensors [base,q,t,y]
  input.pipeMaps field

private abbrev PointArgs (m : ℕ) := [Vec 3,Vec 3,CellIntegral.Coeff m,R0,R0,R0,R0,R0,R0]

private def pairingKernel (m : ℕ) : TensorMap (PointArgs m) [R0] :=
  let model : TensorMap (PointArgs m) [CellIntegral.Coeff m,R0] :=
    tensorMap [_f,_g,c,_offset,_charge,_e,_r,t,_ε] => yieldTensors [c,t]
  let payload : TensorMap (PointArgs m) [Vec 3,Vec 3,R0,R0] :=
    tensorMap [f,g,_c,_offset,_charge,e,_r,_t,ε] => yieldTensors [f,g,e,ε]
  let ready : TensorMap [R0,Vec 3,Vec 3,R0,R0] [Vec 3,Vec 3,R0,R0,R0] :=
    tensorMap [v,f,g,e,ε] => yieldTensors [f,g,v,e,ε]
  ((model.pipeMaps (CellIntegral.value m)).pairMaps payload).pipeMaps (ready.pipeMaps pairResidual)

/-- Reuse the same packed adjoint evaluator for every centre, linear, or
quadratic coefficient, on the projected sample of the matching ball. -/
def pairingPointCheck (s : Layout n) (m : ℕ) (j : Fin (count s)) (a : Coefficient (count s))
    (field : TensorMap (FieldInputs s) [Vec 3]) : Region (Data s m) (Tests s) :=
  let values := (fieldView s m field).pairMaps (adjointValue s m j)
  let input : TensorMap (Sample s m) (PointArgs m) :=
    (values.pairMaps (pairingRow s m j a)).pairMaps (pairingGeometry s m)
  ⟨[[]], (sample s m).pipeMaps ((ballSample s m).pipeMaps (input.pipeMaps (pairingKernel m)))⟩

private abbrev CostArgs (m : ℕ) := [R0,CellIntegral.Coeff m,R0,R0,R0,R0,R0,R0]

private def budgetReady : TensorMap [R0,R0,R0,R0,R0,R0,R0] [R0,R0,R0,R0,R0,R0] :=
  tensorMap [moment,frame,offset,charge,e,r,ε] =>
    letTensor target : R0 := ∑ᵀ over [frame,offset] => frame-offset;
    yieldTensors [r,moment,target,e,charge,ε]

private def pairingCostKernel (m : ℕ) : TensorMap (CostArgs m) [R0] :=
  let model : TensorMap (CostArgs m) [CellIntegral.Coeff m] :=
    tensorMap [_frame,c,_offset,_charge,_e,_r,_t,_ε] => yieldTensors [c]
  let keep : TensorMap (CostArgs m) [R0,R0,R0,R0,R0,R0] :=
    tensorMap [frame,_c,offset,charge,e,r,_t,ε] => yieldTensors [frame,offset,charge,e,r,ε]
  ((model.pipeMaps (CellIntegral.moment m)).pairMaps keep).pipeMaps (budgetReady.pipeMaps pairBudget)

/-- Read the exact moment of that row's time polynomial and compare its
volume-weighted enclosure with the proposed coefficient and its charge. -/
def pairingCostCheck (s : Layout n) (m : ℕ) (j : Fin (count s)) (a : Coefficient (count s)) :
    Region (Data s m) (Tests s) :=
  let args : TensorMap (Sample s m) (CostArgs m) :=
    ((frameCoefficient s m j a).pairMaps (pairingRow s m j a)).pairMaps (pairingGeometry s m)
  ⟨[[]], (sample s m).pipeMaps (args.pipeMaps (pairingCostKernel m))⟩

def coefficientRows (k : ℕ) : List (Coefficient k) :=
  [.centre] ++ (List.finRange k).map Coefficient.linear ++
    (List.finRange k).flatMap (fun i =>
      ((List.finRange k).filter fun l => decide (i ≤ l)).map (Coefficient.quadratic i))

def pairChecks (s : Layout n) (m : ℕ)
    (field : Coefficient (count s) → TensorMap (FieldInputs s) [Vec 3]) : List (Region (Data s m) (Tests s)) :=
  ((List.finRange (count s)).filter (shiftLayout s).adjoint).flatMap fun j =>
    (coefficientRows (count s)).map fun a =>
      (pairingPointCheck s m j a (field a)).inter (pairingCostCheck s m j a)

/-- Extend the offset residuals with the coefficient field's actual tensor
map, tested against the common adjoint and independently charged moment. -/
def withPairs (s : Layout n) (m : ℕ) (field : Coefficient (count s) → TensorMap (FieldInputs s) [Vec 3]) :
    Certificate (Data s m) (Tests s) :=
  let base := candidate s m
  ⟨base.premise, base.conclusion.inter ((pairChecks s m field).foldr Region.inter ⟨[],.ret .nil⟩)⟩

end AlpogeBuckmaster.Translation.OffsetEnclosure
