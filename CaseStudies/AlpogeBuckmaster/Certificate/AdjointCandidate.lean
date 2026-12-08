import Certificate.AdjointShape
import Certificate.CellConstants

namespace AlpogeBuckmaster.Translation.AdjointCandidate
open NumericalCertificates RealNode ComplexNode ProfileField

/-- The adjoint selection is inherited from the shift layout. The additional
static data describe only the common adjoint chart and each field's keys. -/
structure Layout (n : ℕ) where
  base : RowActuators.Layout n
  adjointChart : Chart
  adjointMembers : Fin base.rowShift.shift.chart.parameters → List Member

def adjointLayout (s : Layout n) : AdjointShape.Layout s.base.rowShift.shift.chart.parameters :=
  ⟨s.adjointChart,s.base.rowShift.shift.adjoint,s.adjointMembers⟩

abbrev baseWidth (s : Layout n) := (ShapeCandidate.Data s.base).shape.head!
abbrev adjointWidth (s : Layout n) := (AdjointShape.Data (adjointLayout s)).shape.head!
abbrev Data (s : Layout n) := CVec (baseWidth s + adjointWidth s)
abbrev Tests (s : Layout n) := ShapeCandidate.Tests s.base

def baseInput (s : Layout n) : TensorMap [Data s] [ShapeCandidate.Data s.base] :=
  tensorMap [w] =>
    letTensor v : ShapeCandidate.Data s.base := RowFamily.takePrefix w;
    yieldTensors [v]

def adjointView (s : Layout n) (w : Slot Γ (Data s)) : Step Γ (AdjointShape.Data (adjointLayout s)) :=
  ∑ᵀ (i) over [w[j] as z] => δ[j, .integer (baseWidth s)+i] * z.re

def baseArgs (s : Layout n) :
    TensorMap (Data s :: Tests s) (ShapeCandidate.Data s.base :: ShapeCandidate.Tests s.base) :=
  tensorMap [w,ε,r,z,v,q,σ,y,h] =>
    letTensor base : ShapeCandidate.Data s.base := RowFamily.takePrefix w;
    yieldTensors [base,ε,r,z,v,q,σ,y,h]

def adjointArgs (s : Layout n) : TensorMap (Data s :: Tests s) [AdjointShape.Data (adjointLayout s),R0] :=
  tensorMap [w,ε,_r,_z,_v,_q,_σ,_y,_h] =>
    letTensor data : AdjointShape.Data (adjointLayout s) := adjointView s w;
    yieldTensors [data,ε]

/-- Check the original cell constants and the appended adjoint fields on the
same tensor. The tests and their positive slack stay shared. -/
def certificate (s : Layout n) : Certificate (Data s) (Tests s) where
  premise := ⟨[[]],tensorMap [_w,ε,_r,_z,_v,_q,_σ,_y,_h] => yieldTensors [ε]⟩
  conclusion :=
    let base := (CellConstants.certificate s.base).conclusion
    let adjoint := (AdjointShape.certificate (adjointLayout s)).conclusion
    Region.inter ⟨base.shapes,(baseArgs s).pipeMaps base.residuals⟩
      ⟨adjoint.shapes,(adjointArgs s).pipeMaps adjoint.residuals⟩

end AlpogeBuckmaster.Translation.AdjointCandidate
