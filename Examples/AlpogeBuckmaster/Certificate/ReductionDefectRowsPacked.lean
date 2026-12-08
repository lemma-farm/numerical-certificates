import Certificate.ReductionDefectPairing
import Certificate.DefectRowsPacked

namespace AlpogeBuckmaster.Translation.ReductionDefectRowsPacked
open NumericalCertificates RealNode
open ReductionAdjoint (Layout)
open ReductionDefectEnergy (parameters)
open private pull from Certificate.AppendBlock

abbrev parentWidth (s : Layout n) (degree : ℕ) :=
  ReductionDefectPairing.width s + ReductionActuatorPairing.blockWidth s degree
abbrev Data (s : Layout n) (degree rows terms : ℕ) :=
  AppendBlock.Data (parentWidth s degree) (DefectRowsPacked.width rows terms)
abbrev Tests (s : Layout n) (rows : ℕ) := Vec rows :: ReductionDefectPairing.Tests s

def parentInput (s : Layout n) (degree rows terms : ℕ) :
    TensorMap [Data s degree rows terms] [ReductionDefectPairing.Data s degree] :=
  AppendBlock.prefixMap _ _

def energyInput (s : Layout n) (degree : ℕ) :
    TensorMap [ReductionDefectPairing.Data s degree] [ReductionDefectEnergy.Data s] :=
  AppendBlock.prefixMap (ReductionDefectPairing.width s) (ReductionActuatorPairing.blockWidth s degree)

def parentArgs (s : Layout n) (degree rows terms : ℕ) :
    TensorMap (Data s degree rows terms :: Tests s rows)
      (ReductionDefectPairing.Data s degree :: ReductionDefectPairing.Tests s) :=
  tensorMap [w,_x,ε,r,z,v,q,t,y,h] =>
    letTensor orig : ReductionDefectPairing.Data s degree := RowFamily.takePrefix w;
    yieldTensors [orig,ε,r,z,v,q,t,y,h]

def rowArgs (s : Layout n) (degree rows terms : ℕ) :
    TensorMap (Data s degree rows terms :: Tests s rows)
      (DefectRowsPacked.Query (ReductionScalarBudgets.Data s) (parameters s) rows terms) :=
  let inp : TensorMap (Data s degree rows terms :: Tests s rows) [Data s degree rows terms] :=
    .ret (.cons .here .nil)
  let old := (inp.pipeMaps (parentInput s degree rows terms)).pipeMaps (energyInput s degree)
  let budget := old.pipeMaps (ReductionDefectEnergy.baseInput s)
  let rowBlock := inp.pipeMaps (AppendBlock.suffixMap (parentWidth s degree) (DefectRowsPacked.width rows terms))
  let εx : TensorMap (Data s degree rows terms :: Tests s rows) [R0,Vec rows] :=
    tensorMap [_w,x,ε,_r,_z,_v,_q,_t,_y,_h] => yieldTensors [ε,x]
  let seed : TensorMap (Data s degree rows terms :: Tests s rows) [Vec (parameters s)] :=
    tensorMap [_w,_x,_ε,_r,_z,_v,q,_t,_y,_h] => yieldTensors [q]
  let point := ((old.pipeMaps (ReductionDefectEnergy.shiftInput s)).pairMaps seed).pipeMaps
    (ShiftEnclosure.projectSeed (ReductionScalars.shape s).rowShift.shift)
  let sample : TensorMap (Data s degree rows terms :: Tests s rows) [R0,Vec 3] :=
    tensorMap [_w,_x,_ε,_r,_z,_v,_q,t,y,_h] =>
      letTensor phase : R0 := ∑ᵀ over [t] => (|t| - |t - 1| + 1) / 2;
      yieldTensors [phase,y]
  (((budget.pairMaps rowBlock).pairMaps εx).pairMaps point).pairMaps sample

/-- Append one physical generator query and reuse the original independent scalar slack. -/
def certificate (s : Layout n) (eval : ReductionDefectEnergy.Eval s) (degree terms : ℕ)
    (L : DefectRowsPacked.Layout (ReductionScalarBudgets.Data s) (parameters s) rows) :
    Certificate (Data s degree rows terms) (Tests s rows) :=
  let base := ReductionDefectPairing.certificate s eval degree
  let args := parentArgs s degree rows terms
  ⟨pull args base.premise, (pull args base.conclusion).inter (pull (rowArgs s degree rows terms)
    (DefectRowsPacked.checks L terms))⟩

end AlpogeBuckmaster.Translation.ReductionDefectRowsPacked
