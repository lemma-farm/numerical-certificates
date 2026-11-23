import Certificate.OffsetEnclosurePairs

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates RealNode
open InstantiationCandidate (Layout)
open private dataMap from Certificate.AppendBlock

private def projectedQuery (s : Layout n) (m : ℕ) : TensorMap (Sample s m) [Vec (count s)] :=
  let seed : TensorMap (Sample s m) [Vec (count s)] :=
    tensorMap [_base,_block,_ε,q,_t,_y] => yieldTensors [q]
  let shift := dataMap (shiftInput s) (SampleTests s m)
  (shift.pairMaps seed).pipeMaps (ShiftEnclosure.projectSeed (shiftLayout s))

def defectFieldInputs (s : Layout n) (m : ℕ) : TensorMap (Sample s m) (FieldInputs s) :=
  let base : TensorMap (Sample s m) [ReductionCandidate.Data s] := .ret (.cons .here .nil)
  let timePoint : TensorMap (Sample s m) [R0, Vec 3] :=
    tensorMap [_base,_block,_ε,_q,t,y] => yieldTensors [t,y]
  (base.pairMaps (projectedQuery s m)).pairMaps timePoint

/-- Compare the actual sampled defect with the exterior envelope at the
parameter supplied by the original admissible-domain projection. -/
def defectCheck (s : Layout n) (m : ℕ) (field : TensorMap (FieldInputs s) [Vec 3]) :
    Region (Data s m) (Tests s) :=
  exteriorCheck s m 0 ((defectFieldInputs s m).pipeMaps field)

def withDefectTail (s : Layout n) (m : ℕ) (field : TensorMap (FieldInputs s) [Vec 3]) :
    Certificate (Data s m) (Tests s) :=
  let base := candidate s m
  ⟨base.premise, base.conclusion.inter (defectCheck s m field)⟩

end AlpogeBuckmaster.Translation.OffsetEnclosure
