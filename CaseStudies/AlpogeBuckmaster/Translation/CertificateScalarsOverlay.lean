import Translation.CertificateScalars
import Translation.DefectL2

namespace AlpogeBuckmaster.Translation.CertificateScalars

open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation Breakdown.CellLayerSystem
open RowActuators (Layout)
open ShapeCandidate (Data)
noncomputable section

/-- Install the checked scalar, frame, period and parameter fields on an extended
candidate. Its pressure, multiplier, actuator, adjoint and mesh fields are retained. -/
def installData (s : Layout n) (w : Tensor (Data s))
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) :
    CellLayerData s.rowShift.shift.chart.parameters C nE nM :=
  let t := s.rowShift.shift
  let table := shiftTable s w
  let v := value s w
  let p := ShiftEnclosure.familyAt t table
  let c := withScalars v (ShiftEnclosure.withParameters t table D.cert)
  {D with
    cert := {c with
      weight := v .weight
      weightFn := fun _ => v .weight
      rowBound := v .rowBound
      gapSize := v .gapSize
      formShift := v .formShift
      coerciveL2 := v .coerciveL2
      coercivePin := v .coercivePin
      period := ShapeValues.periodAt t (ShapeCandidate.shapeData s w)
      profile := p
      target := fun q i => pinValue (D.cert.pin i) (fun σ y => fderiv ℝ (p q σ) y)}
    coercivity := v .coercivity
    pinWeight := v .pinWeight
    pieces := fun q => {D.pieces q with cμ := v .cMu}}

theorem installedScalars (s : Layout n) (w : (certificate s).witness)
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM)
    (X : Instance.InstanceData s.rowShift.shift.chart.parameters C nE nM) (N : CoerciveNumbers)
    (B : ReductionEntries s.rowShift.shift.chart.parameters) :
    ScalarBoundsOn (installData s w.val D) (decodedInstance s w.val X)
      (decodedNumbers s w.val N) (decodedReduction s w.val B) := by
  let t := s.rowShift.shift
  let v := ShiftEnclosure.scalarWitness t (shiftWitness s w)
  apply scalarBoundsOn_of_witness _ _ _ _ v
  intro f
  have same : scalarValue v.val f = value s w.val f := ShiftEnclosure.scalarData_value t _ f
  rw [same]
  cases f <;> first | rfl | exact (decodeTwist_cast (twist_value s w)).symm

attribute [local irreducible] Region.Mem

private theorem period_pass (s : Layout n) (w : (certificate s).witness)
    (x : Tuple Tensor (ShapeCandidate.Tests s))
    (hx : (ShapeCandidate.certificate s).premise.Mem w.val x) :
    (periodCheck s).Mem w.val x := by
  have pass := w.property x hx
  simp only [certificate, Region.inter_mem] at pass
  exact pass.2.2

theorem installedDomainFrame (s : Layout n) (w : (certificate s).witness)
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM)
    (modeClass : Bridge.IsModeClass D.cert.symmetries ProfileKey.azimuthOrder) :
    DomainFrame (installData s w.val D).cert := by
  let t := s.rowShift.shift
  let d := (installData s w.val D).cert
  let shift := shiftWitness s w
  have signs := ShiftEnclosure.parameter_signs t shift
  have frame := ShiftEnclosure.frame_clauses t (shiftWitness s w) D.cert
  rw [shiftWitness_value] at frame
  change DomainFrame d
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact signs.1
  · exact signs.2
  · intro q hq
    exact period_le_of_passes s (shapeWitness s w) (period_pass s w) D.cert q hq
  · exact twist_mem (d := d) (decodeTwist_cases _) (fun _ => half_mem_of_modeClass modeClass)
  · exact frame.1
  · exact frame.2

theorem installedTargetGap_eq_zero (s : Layout n) (w : Tensor (Data s))
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM)
    (q : Fin s.rowShift.shift.chart.parameters → ℝ) : (installData s w D).cert.targetGap q = 0 := by
  funext i
  exact sub_self _

/-- When the stronger decoder already uses the shared profile and period, its
defect pairing and norm tests apply to the installed data verbatim. -/
theorem installedDefect_eq (s : Layout n) (w : Tensor (Data s))
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM)
    (profile : D.cert.profile = ShiftEnclosure.familyAt s.rowShift.shift (shiftTable s w))
    (period : D.cert.period = ShapeValues.periodAt s.rowShift.shift (ShapeCandidate.shapeData s w)) :
    (installData s w D).cert.defect = D.cert.defect := by
  unfold ExtendedCertificateData.defect
  change (fun q => weakDefectField (ShapeValues.periodAt s.rowShift.shift (ShapeCandidate.shapeData s w) q)
    (ShiftEnclosure.familyAt s.rowShift.shift (shiftTable s w) q) (D.cert.profileSecondDeriv q)
    (D.cert.pressureGrad q) D.cert.actuator (D.cert.multiplier q)) = _
  rw [← profile, ← period]

end
end AlpogeBuckmaster.Translation.CertificateScalars
