import Certificate.InstantiationCandidate
import Translation.AdjointCandidate
import Translation.AppendBlock

namespace AlpogeBuckmaster.Translation.InstantiationCandidate
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation Breakdown.CellLayerSystem
noncomputable section

def baseData (s : Layout n) (w : Tensor (Data s)) : Tensor (AdjointCandidate.Data s.base) :=
  AppendBlock.baseData (pressureWidth s) w

def pressureData (s : Layout n) (w : Tensor (Data s)) : Tensor (PressureShape.Data s.pressure) :=
  AppendBlock.blockData (width s) w

def baseWitness (s : Layout n) (w : (certificate s).witness) : (AdjointCandidate.certificate s.base).witness :=
  AppendBlock.baseWitness _ _ w

def pressureWitness (s : Layout n) (w : (certificate s).witness) : (PressureShape.certificate s.pressure).witness :=
  AppendBlock.blockWitness _ _ w (fun ε h => by
    refine ⟨.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0)
      (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) .nil)))))), ?_⟩
    exact h)

def shiftTable (s : Layout n) (w : Tensor (Data s)) :=
  RowActuators.shiftTable s.base.base (ShapeCandidate.baseData s.base.base
    (AdjointCandidate.baseData s.base (baseData s w)))

def profile (s : Layout n) (w : Tensor (Data s)) :=
  ShiftEnclosure.decodeProfile s.base.base.rowShift.shift (shiftTable s w)

/-- Install the pressure gradient of the same paper profile as the shift and
adjoint data. The decoded pressure uses the moving parameters of that profile. -/
def withPressure (D : CellLayerData k C nE nM) (p : ProfileShapeEntry k) (pr : PressureShapeEntry k) :
    CellLayerData k C nE nM :=
  { D with cert := { D.cert with
      pressureGrad := fun q σ y => gradient (fun z => pr.pressure p q σ z - ‖p.field q σ z‖ ^ 2 / 2) y}}

/-- The base decoder only updates its own fields and preserves the supplied
pressure gradient. -/
theorem preserved_pressure (s : AdjointCandidate.Layout n) (w : Tensor (AdjointCandidate.Data s))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData s.base.rowShift.shift.chart.parameters C nE nM)
    (count : D.mesh.count = n) (F : GivenShapeEntry s.base.rowShift.shift.chart.parameters) :
    (AdjointCandidate.decodedData s w reps D count F).cert.pressureGrad = D.cert.pressureGrad := by
  simp only [AdjointCandidate.decodedData, ShapeCandidate.decodedData, RowActuators.partialData,
    RowInstance.withRowData, ShiftEnclosure.withProfileData, ShiftEnclosure.withCoercivityData,
    ActuatorSupport.withActuators, ShapeValues.withShapeValues, ShiftEnclosure.withShiftData,
    ShiftEnclosure.withParameters, AdjointShape.withAdjointData]

/-- The shared row, actuator and shift blocks are unchanged by installing
the pressure. All quantities below are projections of one candidate. -/
structure Facts (s : Layout n) (w : Tensor (Data s))
    (d : CellLayerData s.base.base.rowShift.shift.chart.parameters C nE nM)
    (F : GivenShapeEntry s.base.base.rowShift.shift.chart.parameters) (N : CoerciveNumbers)
    (pr : PressureShapeEntry s.base.base.rowShift.shift.chart.parameters) : Prop where
  constants : CellConstants.Holds d (RowInstance.weightCap s.base.base.rowShift
    (RowActuators.rowData s.base.base (ShapeCandidate.baseData s.base.base (AdjointCandidate.baseData s.base (baseData s w)))))
  azimuth : d.azimuthOrder = 19
  rows : Instance.IsRowInstance d (RowInstance.weightCap s.base.base.rowShift
    (RowActuators.rowData s.base.base (ShapeCandidate.baseData s.base.base (AdjointCandidate.baseData s.base (baseData s w)))))
  actuators : let b := ShapeCandidate.baseData s.base.base (AdjointCandidate.baseData s.base (baseData s w))
    ActuatorSupportFacts d (ActuatorSupport.shapeEntry (RowActuators.supportLayout s.base.base) b F)
      (ActuatorSupport.supportRadius (RowActuators.supportLayout s.base.base) b)
  shape_valueSets : ShapeValuesFacts d
  instantiation : InstantiationBounded d (profile s w) pr (AdjointCandidate.decodeAdjoint s.base (baseData s w))
  shift_numbers : CellLayerSystem.ShiftNumbersBounded d (profile s w)
    (ShiftEnclosure.decodeShift s.base.base.rowShift.shift (shiftTable s w))
  coerciveL2_ge : let ν := ShiftEnclosure.withCoercivityNumbers s.base.base.rowShift.shift (shiftTable s w) N
    Real.sqrt ((1 + ν.epsSup + ν.epsGradSup / Real.sqrt d.cert.weight)^2 / d.coercivity +
      ν.ratio / (d.pieces 0).cμ) / Real.sqrt d.coercivity ≤ d.cert.coerciveL2
  coercivePin_ge : Real.sqrt (d.pinWeight / d.coercivity) ≤ d.cert.coercivePin

def dataWithPressure (s : Layout n) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.base.base.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry s.base.base.rowShift.shift.chart.parameters)
    (pr : PressureShapeEntry s.base.base.rowShift.shift.chart.parameters) :=
  AdjointCandidate.decodedData s.base (baseData s w) reps (withPressure D (profile s w) pr) count F

theorem facts_of_pressure_fields
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.base.base.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry s.base.base.rowShift.shift.chart.parameters) (N : CoerciveNumbers)
    (pr : PressureShapeEntry s.base.base.rowShift.shift.chart.parameters)
    (centre : IsPressureFieldData pr.centre) (tangent : ∀ i, IsPressureFieldData (pr.tangent i)) :
    Facts s w.val (dataWithPressure s w.val reps D count F pr) F N pr := by
  let p := profile s w.val
  let d := dataWithPressure s w.val reps D count F pr
  let A := withPressure D p pr
  let v : (AdjointCandidate.certificate s.base).witness := ⟨baseData s w.val,(baseWitness s w).property⟩
  obtain ⟨hc,az,rows,acts,shapes,hp,ha,hs,L2,pin⟩ :=
    AdjointCandidate.adjointCandidate_of_witness regularity agree s.base v reps A count F N
  have hprofile : IsProfileShapeEntry d p := hp
  refine ⟨hc,az,rows,acts,shapes,⟨hp,⟨centre,tangent,?_⟩,ha⟩,hs,L2,pin⟩
  intro q σ y
  have hg : d.cert.pressureGrad = A.cert.pressureGrad :=
    preserved_pressure s.base (baseData s w.val) reps A count F
  rw [hg,hprofile.profile_eq q]
  rfl

end
end AlpogeBuckmaster.Translation.InstantiationCandidate
