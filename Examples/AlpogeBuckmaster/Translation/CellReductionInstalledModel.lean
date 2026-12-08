import Translation.CellReductionInstalledCosts
import Certificate.CellReductionModel
import Translation.CellReductionCoefficientRows
import Translation.CellReductionReference
import Translation.CellReductionParameters

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates RealNode
open private applyAt from Translation.CellReductionReference
noncomputable section

private def referenceVelocity (t : ShiftEnclosure.Layout) :
    TensorMap [ShiftEnclosure.Data t,R0,Vec 3] [Vec 3] :=
  let prepare : TensorMap [ShiftEnclosure.Data t,R0,Vec 3] [ShiftEnclosure.Data t,Vec t.chart.parameters,R0,Vec 3] :=
    tensorMap [ref,σ,y] =>
      letTensor q : Vec t.chart.parameters := ∑ᵀ (i) over [] => 0;
      yieldTensors [ref,q,σ,y]
  prepare.pipeMaps (ShiftEnclosure.referenceField t)

def installedModelLayout (s : InstanceData.Reduction.Layout n width c e m) (extra : ℕ) :
    Model.Layout (Data s extra) n :=
  let ref := reductionChargeFields s extra
  ⟨s.model, installedModel s extra, (reductionInput s extra).pipeMaps (InstanceData.Reduction.wallInput s),
    applyAt ref.reference [R0,Vec 3] (referenceVelocity ref.shift), ref.hessian⟩

variable {n width c e m extra : ℕ} {s : InstanceData.Reduction.Layout n width c e m}
local notation "P" => Data s extra
local notation "k" => InstanceData.Reduction.parameters s
local notation "S" => RowActuators.Layout.rowShift (InstanceData.Reduction.rowLayout s)

def installedPrograms (l : Record s extra) (rows : ResolvedCoefficientRows P S) (basis : BasisFields P n) :
    Programs P n k :=
  reductionPrograms s extra (installedCosts s extra l) (parameterDomain P k)
    (resolvedCoefficientFields rows) (reductionChargeFields s extra) basis

def installedCertificate (l : Record s extra) (rows : ResolvedCoefficientRows P S) (basis : BasisFields P n)
    (pivots : CellCalculusRecord.ParameterSlices (installedRecord s extra l).toLayout) :
    Certificate P (JointTests (Tests s) []) :=
  withParameters s extra (installedPrograms (s := s) (extra := extra) l rows basis) pivots

def completeCellCertificate (l : Record s extra) (rows : ResolvedCoefficientRows P S) (basis : BasisFields P n)
    (pivots : CellCalculusRecord.ParameterSlices (installedRecord s extra l).toLayout) :
    Certificate P (JointTests (JointTests (Tests s) []) Model.Tests) :=
  join (identityView P) (identityView P) (installedCertificate (s := s) (extra := extra) l rows basis pivots)
    (Model.certificate (installedModelLayout s extra))

variable {l : Record s extra}
variable {rows : ResolvedCoefficientRows (Data s extra) (InstanceData.Reduction.rowLayout s).rowShift}
variable {basis : BasisFields (Data s extra) n}
variable {pivots : CellCalculusRecord.ParameterSlices (installedRecord s extra l).toLayout}

attribute [local irreducible] installedCertificate Model.certificate join

set_option maxHeartbeats 750000 in
def installedWitness (w : (completeCellCertificate (s := s) (extra := extra) l rows basis pivots).witness) :
    (installedCertificate (s := s) (extra := extra) l rows basis pivots).witness := by
  unfold completeCellCertificate at w
  exact firstWitness (identityView P) (identityView P) (installedCertificate (s := s) (extra := extra) l rows basis pivots)
    (Model.certificate (installedModelLayout s extra)) w

set_option maxHeartbeats 750000 in
def modelWitness (w : (completeCellCertificate (s := s) (extra := extra) l rows basis pivots).witness) :
    (Model.certificate (installedModelLayout s extra)).witness := by
  unfold completeCellCertificate at w
  exact lastWitness (identityView P) (identityView P) (installedCertificate (s := s) (extra := extra) l rows basis pivots)
    (Model.certificate (installedModelLayout s extra)) w

end
end AlpogeBuckmaster.Translation.CellReduction
