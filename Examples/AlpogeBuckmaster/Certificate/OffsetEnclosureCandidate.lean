import Certificate.OffsetEnclosure
import Certificate.ReductionCandidate
import Certificate.PotentialLayout
import Certificate.AdjointEnclosurePack

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates RealNode ComplexNode
open InstantiationCandidate (Layout)
open private dataMap pull from Certificate.AppendBlock
open private liftRefs inputRefs from NumericalCertificates.DSL

abbrev count (s : Layout n) := ReductionCandidate.parameters s
abbrev shiftLayout (s : Layout n) := s.base.base.rowShift.shift
abbrev adjointLayout (s : Layout n) := AdjointCandidate.adjointLayout s.base

inductive Coefficient (k : ℕ) where
  | centre
  | linear (i : Fin k)
  | quadratic (i l : Fin k)

def Coefficient.column {k : ℕ} : Coefficient k → ℕ
  | .centre => 0
  | .linear i => 1+i.val
  | .quadratic i l => 1+k+i.val*k+l.val

abbrev coefficients (k : ℕ) := 1+k+k*k
abbrev pairingWidth (k m : ℕ) := k * coefficients k * (3+m)
abbrev blockWidth (k m : ℕ) := pairingWidth k m + 2*(k+1)

-- Each row stores the proposed coefficient, its charge, the uniform model error
-- and the time polynomial. The defect tail is followed by the adjoint tails.
def pairingOffset (m : ℕ) (j : Fin k) (a : Coefficient k) : ℕ :=
  (j.val * coefficients k + a.column) * (3 + m)

def tailOffset (k m row : ℕ) : ℕ := pairingWidth k m + 2*row

abbrev Block (s : Layout n) (m : ℕ) := Vec (blockWidth (count s) m)
abbrev baseWidth (s : Layout n) := ReductionCandidate.width s + ReductionCandidate.linksWidth s
abbrev Data (s : Layout n) (m : ℕ) := AppendBlock.Data (baseWidth s) (blockWidth (count s) m)
abbrev Tests (s : Layout n) := ReferenceInstantiation.Tests s
abbrev SampleTests (s : Layout n) (m : ℕ) := [Block s m, R0, Vec (count s), R0, Vec 3]
abbrev Sample (s : Layout n) (m : ℕ) := ReductionCandidate.Data s :: SampleTests s m

def instantiationInput (s : Layout n) :
    TensorMap [ReductionCandidate.Data s] [InstantiationCandidate.Data s] :=
  (AppendBlock.prefixMap (ReductionCandidate.width s) (ReductionCandidate.linksWidth s)).pipeMaps
    (ReferenceInstantiation.baseInput s)

def adjointInput (s : Layout n) :
    TensorMap [ReductionCandidate.Data s] [AdjointCandidate.Data s.base] :=
  (instantiationInput s).pipeMaps (AppendBlock.prefixMap (InstantiationCandidate.width s)
    (InstantiationCandidate.pressureWidth s))

def shiftInput (s : Layout n) :
    TensorMap [ReductionCandidate.Data s] [ShiftEnclosure.Data (shiftLayout s)] :=
  (adjointInput s).pipeMaps ((AdjointCandidate.baseInput s.base).pipeMaps
    (ShapeCandidate.shiftInput s.base.base))

def phaseInput (t : ShiftEnclosure.Layout) :
    TensorMap [ShiftEnclosure.Data t] [StepPhase.Data t.chart.stepCells t.chart.stepDegree] :=
  tensorMap [w] =>
    letTensor family : ProfileField.FamilyData t.chart t.centre t.tangents :=
      ShiftEnclosure.slice w ScalarField.rowWeightMax.column.succ;
    letTensor centre : ProfileField.Data (t.centre.chart t.chart) t.centre.members :=
      ProfileField.extract t.chart t.centre (ProfileField.header t.chart) family;
    letTensor phase : StepPhase.Data t.chart.stepCells t.chart.stepDegree :=
      ProfileField.stepPrefix t.chart centre;
    yieldTensors [phase]

def radiusOfPhase (a b : ℕ) : TensorMap [StepPhase.Data a b] [R0] :=
  tensorMap [phase] =>
    letTensor length : R0 := StepPhase.lengthSlot (n:=a) (d:=b) phase;
    letTensor knots : Vec (a+3) := StepPhase.knotsSlot (n:=a) (d:=b) phase;
    letTensor edge : R0 := ShiftEnclosure.readAt knots 1;
    letTensor radius : R0 := ∑ᵀ over [length,edge] => length*edge/(1-edge);
    yieldTensors [radius]

def radiusInput (s : Layout n) : TensorMap [ReductionCandidate.Data s] [R0] :=
  (shiftInput s).pipeMaps ((phaseInput (shiftLayout s)).pipeMaps
    (radiusOfPhase (shiftLayout s).chart.stepCells (shiftLayout s).chart.stepDegree))

def blockInputs (s : Layout n) (m : ℕ) : TensorMap (Data s m :: Tests s) [Block s m] :=
  dataMap (AppendBlock.suffixMap (baseWidth s) (blockWidth (count s) m)) (Tests s)

def sample (s : Layout n) (m : ℕ) : TensorMap (Data s m :: Tests s) (Sample s m) :=
  let base : TensorMap (Data s m :: Tests s) [ReductionCandidate.Data s] :=
    dataMap (AppendBlock.prefixMap (baseWidth s) (blockWidth (count s) m)) (Tests s)
  let point : TensorMap (Data s m :: Tests s) [R0, Vec (count s), R0, Vec 3] :=
    tensorMap [_w,ε,_r,_z,_v,q,σ,y,_h] => yieldTensors [ε,q,σ,y]
  (base.pairMaps (blockInputs s m)).pairMaps point

private def adjointRowInput (s : Layout n) (j : Fin (count s)) :
    TensorMap [AdjointCandidate.Data s.base]
      [ProfileField.Data (adjointLayout s).chart ((adjointLayout s).members j)] :=
  let a := adjointLayout s
  tensorMap [base] =>
    letTensor adj : AdjointShape.Data a := AdjointCandidate.adjointView s.base base;
    letTensor row : ProfileField.Data a.chart (a.members j) :=
      AdjointShape.fieldView a.chart (a.members j) (a.offset j) adj;
    yieldTensors [row]

private def adjointQuery (s : Layout n) (m : ℕ) :
    TensorMap (Sample s m) [Vec (adjointLayout s).chart.parameters, R0, Vec 3] :=
  tensorMap [_base,_block,_ε,_q,σ,y] =>
    letTensor zero : Vec (adjointLayout s).chart.parameters := ∑ᵀ (i) over [] => 0;
    yieldTensors [zero,σ,y]

/-- Read the adjoint field from the same instantiation prefix as the link
decoder. The selected adjoint has no moving parameter. -/
def adjointValue (s : Layout n) (m : ℕ) (j : Fin (count s)) :
    TensorMap (Sample s m) [Vec 3] :=
  let a := adjointLayout s
  let field := (dataMap (adjointInput s) (SampleTests s m)).pipeMaps (adjointRowInput s j)
  (field.pairMaps (adjointQuery s m)).pipeMaps (ProfileField.evaluate a.chart (a.members j))

def tailScalars (s : Layout n) (m row : ℕ) :
    TensorMap (Sample s m) [R0,R0,R0,R0,R0] :=
  let radius := dataMap (radiusInput s) (SampleTests s m)
  let rest : TensorMap (Sample s m) [R0,R0,R0,R0] :=
    tensorMap [_base,block,ε,_q,_σ,y] =>
      letTensor ySq : R0 := ShiftEnclosure.normSq y;
      letTensor yNorm : R0 := ∑ᵀ over [ySq] => Expr.sqrt ySq;
      letTensor height : R0 := ShiftEnclosure.readAt block (tailOffset (count s) m row);
      letTensor bound : R0 := ShiftEnclosure.readAt block (tailOffset (count s) m row+1);
      yieldTensors [yNorm,height,bound,ε]
  radius.pairMaps rest

/-- The positive part is zero in the ball. At every exterior point it preserves
the sign of the tail margin, so the global test checks only the intended region. -/
private def exteriorArgs : TensorMap [Vec 3,R0,R0,R0,R0,R0] [Vec 3,R0,R0,R0,R0] :=
  tensorMap [value,r,s,h,_bound,_ε] =>
    letTensor zero : R0 := ∑ᵀ over [] => 0;
    yieldTensors [value,s,r,h,zero]

private def exteriorKeep : TensorMap [Vec 3,R0,R0,R0,R0,R0] [R0,R0,R0] :=
  tensorMap [_value,r,s,_h,_bound,ε] => yieldTensors [r,s,ε]

private def exteriorGate : TensorMap [R0,R0,R0,R0] [R0] :=
  tensorMap [margin,r,s,ε] =>
    letTensor residual : R0 := ∑ᵀ over [margin,r,s,ε] =>
      ((s-r+|s-r|)/2) * margin + ε;
    yieldTensors [residual]

def exteriorResidual : TensorMap [Vec 3,R0,R0,R0,R0,R0] [R0] :=
  ((exteriorArgs.pipeMaps tailResidual).pairMaps exteriorKeep).pipeMaps exteriorGate

def exteriorCheck (s : Layout n) (m row : ℕ) (field : TensorMap (Sample s m) [Vec 3]) :
    Region (Data s m) (Tests s) :=
  ⟨[[]], (sample s m).pipeMaps ((field.pairMaps (tailScalars s m row)).pipeMaps exteriorResidual)⟩

def tailCostCheck (s : Layout n) (m row : ℕ) : Region (Data s m) (Tests s) :=
  let cost : TensorMap [R0,R0,R0,R0,R0] [R0,R0,R0,R0] :=
    tensorMap [r,_y,h,b,ε] => yieldTensors [r,h,b,ε]
  ⟨[[],[],[]], (sample s m).pipeMaps
    ((tailScalars s m row).pipeMaps (cost.pipeMaps tailBudget))⟩

def adjointCheck (s : Layout n) (m : ℕ) (j : Fin (count s)) : Region (Data s m) (Tests s) :=
  (tailCostCheck s m j.val.succ).inter (exteriorCheck s m j.val.succ (adjointValue s m j))

def radiusCheck (s : Layout n) (m : ℕ) : Region (Data s m) (Tests s) :=
  ⟨[[]], (sample s m).pipeMaps (dataMap (radiusInput s) (SampleTests s m))⟩

def checks (s : Layout n) (m : ℕ) : List (Region (Data s m) (Tests s)) :=
  [radiusCheck s m, tailCostCheck s m 0] ++
    ((List.finRange (count s)).filter (shiftLayout s).adjoint).map (adjointCheck s m)

def extraChecks (s : Layout n) (m : ℕ) : Region (Data s m) (Tests s) :=
  (checks s m).foldr Region.inter ⟨[], .ret .nil⟩

/-- Keep the reduction witness and test the packed tail costs and exact adjoint
values on its common spatial sample. Additional coefficient-field tests can be
intersected with this same conclusion. -/
def candidate (s : Layout n) (m : ℕ) : Certificate (Data s m) (Tests s) :=
  let base := ReductionCandidate.certificate s
  let args := AppendBlock.baseArgs (baseWidth s) (blockWidth (count s) m) (Tests s)

  ⟨pull args base.premise, (pull args base.conclusion).inter (extraChecks s m)⟩

abbrev ExtendedData (s : Layout n) (m a : ℕ) := AppendBlock.Data a (blockWidth (count s) m)

def extensionInput (s : Layout n) (m : ℕ) (view : TensorMap [CVec a] [ReductionCandidate.Data s]) :
    TensorMap [ExtendedData s m a] [Data s m] :=
  let b := blockWidth (count s) m
  let data := ((AppendBlock.prefixMap a b).pipeMaps view).pairMaps (AppendBlock.suffixMap a b)
  data.pipeMaps (AdjointEnclosure.pack (baseWidth s) b)

def extensionArgs (s : Layout n) (m : ℕ) (view : TensorMap [CVec a] [ReductionCandidate.Data s]) :
    TensorMap (ExtendedData s m a :: Tests s) (Data s m :: Tests s) :=
  (dataMap (extensionInput s m view) (Tests s)).pairMaps (.ret (liftRefs _ (inputRefs (Tests s))))

/-- Attach the offset suffix to an outer certificate carrying a view of the
original reduction data. The other blocks and all original tests are shared. -/
def extend (s : Layout n) (m : ℕ) (base : Certificate (CVec a) (Tests s))
    (view : TensorMap [CVec a] [ReductionCandidate.Data s]) :
    Certificate (ExtendedData s m a) (Tests s) :=
  let coreArgs := AppendBlock.baseArgs a (blockWidth (count s) m) (Tests s)
  ⟨pull coreArgs base.premise, (pull coreArgs base.conclusion).inter (pull (extensionArgs s m view) (extraChecks s m))⟩

end AlpogeBuckmaster.Translation.OffsetEnclosure
