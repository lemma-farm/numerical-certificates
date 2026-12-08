import Certificate.ActuatorEnergy
import Certificate.AppendBlock
import Certificate.ShapeCandidate

namespace AlpogeBuckmaster.Translation.ActuatorEnergyCandidate
open NumericalCertificates RealNode ComplexNode
open private pull from Certificate.AppendBlock

abbrev arity (s : RowActuators.Layout n) := s.rowShift.shift.chart.parameters
abbrev Data (s : RowActuators.Layout n) (a : ℕ) := AppendBlock.Data a (arity s)
abbrev Tests (s : RowActuators.Layout n) := ShapeCandidate.Tests s

def shapeInput (s : RowActuators.Layout n) (shapeView : TensorMap [CVec a] [ShapeCandidate.Data s]) :
    TensorMap [Data s a] [ShapeCandidate.Data s] :=
  (AppendBlock.prefixMap a (arity s)).pipeMaps shapeView

def supportLayout (s : RowActuators.Layout n) (shapeView : TensorMap [CVec a] [ShapeCandidate.Data s]) :
    ActuatorSupport.Layout (Data s a) n (arity s) :=
  let old := RowActuators.supportLayout s
  let rows := (shapeInput s shapeView).pipeMaps (ShapeCandidate.baseInput s)
  { mesh := old.mesh
    walls := rows.pipeMaps old.walls
    radius := rows.pipeMaps old.radius
    chart := old.chart
    members := old.members
    edge := old.edge
    field := fun i => rows.pipeMaps (old.field i) }

def bound (s : RowActuators.Layout n) (shapeView : TensorMap [CVec a] [ShapeCandidate.Data s]) :
    TensorMap [Data s a] [R0] :=
  ActuatorEnergy.boundInput s.rowShift.shift ((shapeInput s shapeView).pipeMaps (ShapeCandidate.shiftInput s))

def budgetArgs (s : RowActuators.Layout n) (a : ℕ) :
    TensorMap (Data s a :: Tests s) [Data s a, R0] :=
  tensorMap [w, ε, _r, _z, _v, _q, _t, _y, _h] => yieldTensors [w, ε]

def sampleArgs (s : RowActuators.Layout n) (a : ℕ) :
    TensorMap (Data s a :: Tests s) [Data s a, R0, R0, Vec 3] :=
  tensorMap [w, ε, _r, _z, _v, _q, t, y, _h] =>
    letTensor phase : R0 := ∑ᵀ over [t] => (|t| - |t - 1| + 1) / 2;
    yieldTensors [w, ε, phase, y]

private def sampleChecks (s : RowActuators.Layout n)
    (shapeView : TensorMap [CVec a] [ShapeCandidate.Data s]) :
    Region (Data s a) (Tests s) :=
  let support := supportLayout s shapeView
  let height := AppendBlock.suffixMap a (arity s)
  let budget := pull (budgetArgs s a) (ActuatorEnergy.budgetCheck support height (bound s shapeView))
  (List.finRange (arity s)).foldr
    (fun i rest => (pull (sampleArgs s a) (ActuatorEnergy.sampleCheck support height i)).inter rest) budget

/-- Append the energy caps while preserving the existing tests on the prefix. -/
def extend (s : RowActuators.Layout n) (shapeView : TensorMap [CVec a] [ShapeCandidate.Data s])
    (base : Certificate (CVec a) (Tests s)) : Certificate (Data s a) (Tests s) where
  premise := pull (AppendBlock.baseArgs a (arity s) _) base.premise
  conclusion := (pull (AppendBlock.baseArgs a (arity s) _) base.conclusion).inter
    (sampleChecks s shapeView)

end AlpogeBuckmaster.Translation.ActuatorEnergyCandidate
