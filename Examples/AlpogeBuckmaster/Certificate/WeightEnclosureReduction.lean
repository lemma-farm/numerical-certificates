import Certificate.InstanceDataReduction
import Certificate.WeightEnclosureAdmissible

namespace AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
open NumericalCertificates RealNode
open InstanceData
open ComplexNode
open Breakdown.CertCell
open private pull from Certificate.AppendBlock

abbrev Parameters (s : Reduction.Layout n width c e m) := LinkedPotentials.parameters s.base.base
abbrev Tests (s : Reduction.Layout n width c e m) := Reduction.Tests s ++ [Vec 3,Flags 2]

def harmonicCatalog (s : Reduction.Layout n width c e m) (reps : Finset Label) : Finset Label :=
  let reference := (fieldModes (Reduction.rowLayout s).rowShift.shift.refMembers).image
    (labelHarmonic ProfileKey.azimuthOrder)
  (insert (0,0) (reps ∪ reference)).biUnion fun β => {β, -β, flipLabel β, -flipLabel β}

def weightInput (s : Reduction.Layout n width c e m) : TensorMap [Reduction.Data s] [CVec width] :=
  (ReductionView.modelLinkInput s.base s.model width).pipeMaps
    ((ModelLink.instanceInput (ReductionView.modelLayout s.base s.model) width).pipeMaps
      (InstanceData.weightInput (Reduction.rowLayout s) width))

def baseArgs (s : Reduction.Layout n width c e m) :
    TensorMap (Reduction.Data s :: Tests s) (Reduction.Data s :: Reduction.Tests s) :=
  tensorMap [w,ε,r,z,v,q,σ,y,h,_d,_i] => yieldTensors [w,ε,r,z,v,q,σ,y,h]

def enclosureArgs (s : Reduction.Layout n width c e m) :
    TensorMap (Reduction.Data s :: Tests s) (Reduction.Data s :: EnclosureTests (Parameters s)) :=
  tensorMap [w,ε,_r,_z,_v,q,σ,y,_h,d,i] => yieldTensors [w,ε,q,σ,y,d,i]

def catalogCheck (s : Reduction.Layout n width c e m) (reps : Finset Label) :
    Region (Reduction.Data s) (Tests s) :=
  ⟨[[]], .bind (t := R0) (∑ᵀ over [] =>
    Expr.toReal (.integer (if s.weights.bounds.labels = harmonicCatalog s reps then 1 else 0)))
    (.ret (.cons .here .nil))⟩

/-- Preserve the entire instance and reduction certificate on its original
tests. The new checks reuse the candidate, slack, parameter seed, time and
point while adding the vorticity direction and integer mode tests. -/
def certificate (s : Reduction.Layout n width c e m)
    (p : EnclosurePrograms (Reduction.Data s) (Parameters s) e m) (reps : Finset Label) :
    Certificate (Reduction.Data s) (Tests s) :=
  let base := Reduction.certificate s
  let extra := enclosureCertificate s.weights.weights s.weights.bounds p
  ⟨pull (baseArgs s) base.premise, (pull (baseArgs s) base.conclusion).inter
    ((pull (enclosureArgs s) extra.conclusion).inter (catalogCheck s reps))⟩

end AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
