import Certificate.ReductionScalarBudgets
import Certificate.AdjointDefectEnclosure

namespace AlpogeBuckmaster.Translation.ReductionDefectEnergy

open NumericalCertificates RealNode
open ReductionAdjoint (Layout)
open private dataMap pull from Certificate.AppendBlock

abbrev m (s : Layout n) := (ReductionScalars.shape s).rowShift.shift.shells
abbrev parameters (s : Layout n) := LinkedPotentials.parameters s.base
abbrev prefixWidth (s : Layout n) := ReductionScalarBudgets.prefixWidth s + 2
abbrev Data (s : Layout n) := AppendBlock.Data (prefixWidth s) (m s+2)
abbrev Tests (s : Layout n) := ReductionScalarBudgets.Tests s
abbrev Eval (s : Layout n) := TensorMap [ReductionScalarBudgets.Data s, Vec (parameters s), R0, Vec 3] [Vec 3]

def baseInput (s : Layout n) : TensorMap [Data s] [ReductionScalarBudgets.Data s] :=
  AppendBlock.prefixMap (prefixWidth s) (m s+2)

def shiftInput (s : Layout n) : TensorMap [Data s] [ShiftEnclosure.Data (ReductionScalars.shape s).rowShift.shift] :=
  let shape := (AppendBlock.prefixMap (ReductionScalarBudgets.prefixWidth s) 2).pipeMaps
    (ReductionScalarBudgets.shapeView s)
  (baseInput s).pipeMaps (shape.pipeMaps (ShapeCandidate.shiftInput (ReductionScalars.shape s)))

def knots (s : Layout n) : TensorMap [Data s] [Vec (m s+2)] :=
  let t := (ReductionScalars.shape s).rowShift.shift
  (shiftInput s).pipeMaps
    (tensorMap [w] =>
      letTensor a : Vec (m s+2) := ShiftEnclosure.slice w (ShiftEnclosure.offKnot t);
      yieldTensors [a])

def bound (s : Layout n) : TensorMap [Data s] [R0] :=
  let caps := (baseInput s).pipeMaps (AppendBlock.suffixMap (ReductionScalarBudgets.prefixWidth s) 2)
  caps.pipeMaps (tensorMap [w] =>
    letTensor a : R0 := ShiftEnclosure.readAt w 0;
    yieldTensors [a])

def projectedSample (s : Layout n) (eval : Eval s) :
    TensorMap [Data s, Vec (parameters s), R0, Vec 3] [Vec 3] :=
  let t := (ReductionScalars.shape s).rowShift.shift
  let head : TensorMap [Data s, Vec (parameters s), R0, Vec 3] [Data s] := .ret (.cons .here .nil)
  let seed : TensorMap [Data s, Vec (parameters s), R0, Vec 3] [Vec (parameters s)] :=
    .ret (.cons (.next .here) .nil)
  let point := ((head.pipeMaps (shiftInput s)).pairMaps seed).pipeMaps (ShiftEnclosure.projectSeed t)
  let timeSpace : TensorMap [Data s, Vec (parameters s), R0, Vec 3] [R0, Vec 3] :=
    .ret (.cons (.next (.next .here)) (.cons (.next (.next (.next .here))) .nil))
  (((head.pipeMaps (baseInput s)).pairMaps point).pairMaps timeSpace).pipeMaps eval

/-- The new heights share the original gauge knots and uniform defect cap. -/
def energyLayout (s : Layout n) (eval : Eval s) :
    AdjointDefectEnclosure.EnergyLayout (Data s) (m s) (parameters s) where
  knots := knots s
  heights := AppendBlock.suffixMap (prefixWidth s) (m s+2)
  bound := bound s
  sample := projectedSample s eval

def query (s : Layout n) :
    TensorMap (Data s :: Tests s) (Data s :: AdjointDefectEnclosure.Tests (parameters s)) :=
  tensorMap [w,ε,_r,_z,_v,q,σ,y,_h] => yieldTensors [w,ε,q,σ,y]

/-- Append a radial energy residual for the actual derivative evaluator. -/
def certificate (s : Layout n) (eval : Eval s) : Certificate (Data s) (Tests s) :=
  let args := AppendBlock.baseArgs (prefixWidth s) (m s+2) (Tests s)
  let base := ReductionScalarBudgets.certificate s
  ⟨pull args base.premise, (pull args base.conclusion).inter
    (pull (query s) (AdjointDefectEnclosure.energyCertificate (energyLayout s eval)).conclusion)⟩

end AlpogeBuckmaster.Translation.ReductionDefectEnergy
