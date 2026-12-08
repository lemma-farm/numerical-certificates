import Certificate.AdjointLinks
import Auxiliary.AdjointLinksFrequency
import Translation.AdjointCandidate
import Translation.AppendBlock
import Translation.Offset

namespace AlpogeBuckmaster.Translation.AdjointLinks
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation
open AdjointCandidate (Layout)
open ShiftEnclosure (packedEntry)
noncomputable section

def multCentre (c : Tensor (Coefficients k)) (l : Fin k) : ℝ := packedEntry c 0 l.val

def multTangent (c : Tensor (Coefficients k)) (i l : Fin k) : ℝ :=
  packedEntry c k (i.val*k+l.val)

def pinCoef (c : Tensor (Coefficients k)) (j l : Fin k) : ℝ :=
  packedEntry c (k+k*k) (j.val*k+l.val)

/-- The offset expansion uses the frequencies already tested on the shared
parameter domain and the newly packed multiplier coefficients. -/
def withAffine (t : ShiftEnclosure.Layout) (f : Tensor (ShapeValues.Data t))
    (c : Tensor (Coefficients t.chart.parameters)) (O : OffsetExpansionEntry t.chart.parameters) :
    OffsetExpansionEntry t.chart.parameters :=
  {O with freqCentre := ShapeValues.frequencyCentre t f, freqTangent := ShapeValues.frequencyTangent t f
          multCentre := multCentre c, multTangent := multTangent c}

/-- Install the affine period and multiplier, the offset charge evaluated
with the decoded domain, and the parameter-independent adjoint coupling. -/
def withLinksData (D : CellLayerData k C nE nM) (c : Tensor (Coefficients k))
    (O : OffsetExpansionEntry k) : CellLayerData k C nE nM :=
  {D with cert := {Offset.withOffsetData D.cert O with coupling := fun _ j l => pinCoef c j l}}

/-- The unfitted branch links the adjoint fields, the parameter-dependent
centre and tangent profiles, and the reciprocal centre frequency. -/
def defectEntries (R : ProfileShapeEntry k) (Z : AdjointShapeEntry k) (c : Tensor (Coefficients k))
    (O : OffsetExpansionEntry k) (r : Fin k → AdjointDefect.AdjointDefectEntry k)
    (j : Fin k) : AdjointDefect.AdjointDefectEntry k :=
  {r j with
    field := shapeInfoField Z.params (Z.field j)
    pinCoef := pinCoef c j
    fittedSet := ∅
    centre := profileCentreAt R
    free := profileTangentAt R
    centrePeriod := O.freqCentre⁻¹
    periodRate := O.freqTangent}

/-- The seven paper links are exact identities of the shared decoders. -/
theorem links_of_data (D : CellLayerData k C nE nM) (R : ProfileShapeEntry k) (Z : AdjointShapeEntry k)
    (c : Tensor (Coefficients k)) (O : OffsetExpansionEntry k) (r : Fin k → AdjointDefect.AdjointDefectEntry k) :
    AdjointEntryLinks (withLinksData D c O) R Z O (defectEntries R Z c O r) where
  field_eq _ _ := rfl
  coupling_eq _ _ _ _ _ := rfl
  fitted_empty _ _ := rfl
  centre_eq _ _ := rfl
  free_eq _ _ _ _ := rfl
  centrePeriod_eq _ _ := by simp only [defectEntries,one_div,inv_inv]
  periodRate_eq _ _ := rfl

/-- The linked period is exactly the period whose strict frequency residual
was checked by the shape candidate. -/
theorem period_withAffine (t : ShiftEnclosure.Layout) (f : Tensor (ShapeValues.Data t))
    (c : Tensor (Coefficients t.chart.parameters)) (O : OffsetExpansionEntry t.chart.parameters)
    (D : CellLayerData t.chart.parameters C nE nM) (q : Fin t.chart.parameters → ℝ) :
    (withLinksData D c (withAffine t f c O)).cert.period q = ShapeValues.periodAt t f q := by
  have h := Offset.period_eq D.cert (withAffine t f c O) q
  rw [one_div] at h
  rw [ShapeValues.periodAt_affine]
  simpa only [inv_inv,withAffine,withLinksData] using congrArg Inv.inv h

theorem multiplier_eq (D : CellLayerData k C nE nM) (c : Tensor (Coefficients k)) (O : OffsetExpansionEntry k)
    (q : Fin k → ℝ) (l : Fin k) :
    (withLinksData D c O).cert.multiplier q l = O.multCentre l + ∑ i, q i * O.multTangent i l :=
  Offset.multiplier_eq D.cert O q l

private theorem offsetSum_withCoupling (d : ExtendedCertificateData k) (O : OffsetExpansionEntry k)
    (coupling : (Fin k → ℝ) → Matrix (Fin k) (Fin k) ℝ) (j : Fin k) :
    offsetSum {d with coupling := coupling} O j = offsetSum d O j := by
  simp only [offsetSum,coordRadius]

theorem offset_eq (D : CellLayerData k C nE nM) (c : Tensor (Coefficients k)) (O : OffsetExpansionEntry k)
    (j : Fin k) :
    (withLinksData D c O).cert.adjointOffset j = offsetSum (withLinksData D c O).cert O j := by
  calc
    (withLinksData D c O).cert.adjointOffset j = (Offset.withOffsetData D.cert O).adjointOffset j := by
      simp only [withLinksData]
    _ = offsetSum (Offset.withOffsetData D.cert O) O j := Offset.offset_eq D.cert O j
    _ = offsetSum (withLinksData D c O).cert O j := by
      simpa only [withLinksData] using
        (offsetSum_withCoupling (Offset.withOffsetData D.cert O) O (fun _ j l => pinCoef c j l) j).symm

/-- The profile, pressure gradient and adjoint fields survive the link update. -/
theorem instantiationBounded_withLinks (D : CellLayerData k C nE nM) (R : ProfileShapeEntry k)
    (Pr : PressureShapeEntry k) (Z : AdjointShapeEntry k) (c : Tensor (Coefficients k))
    (O : OffsetExpansionEntry k) (h : InstantiationBounded D R Pr Z) :
    InstantiationBounded (withLinksData D c O) R Pr Z := by
  obtain ⟨profile,pressure,adjoint⟩ := h
  exact ⟨⟨profile.params_valid,profile.step_valid,profile.centre_valid,profile.centreOrigin_valid,
      profile.tangent_valid,profile.tangentOrigin_valid,profile.azimuth_eq,profile.profile_eq,
      profile.profileSecondDeriv_eq,profile.target_eq⟩,
    ⟨pressure.centre_valid,pressure.tangent_valid,pressure.pressureGrad_eq⟩,
    ⟨adjoint.params_valid,adjoint.azimuth_eq,adjoint.field_valid,adjoint.highOrder_ge,adjoint.adjoint_eq⟩⟩

def baseData (s : Layout n) (w : Tensor (Data s)) : Tensor (AdjointCandidate.Data s) :=
  AppendBlock.baseData (coefficientWidth (parameters s)) w

def coefficients (s : Layout n) (w : Tensor (Data s)) : Tensor (Coefficients (parameters s)) :=
  AppendBlock.blockData (prefixWidth s) w

def baseWitness (s : Layout n) (w : (certificate s).witness) : (AdjointCandidate.certificate s).witness :=
  AppendBlock.baseWitness (AdjointCandidate.certificate s) (coefficientBlock (parameters s)) w

def shapeTable (s : Layout n) (w : Tensor (Data s)) : Tensor (ShapeValues.Data s.base.rowShift.shift) :=
  ShapeCandidate.shapeData s.base (AdjointCandidate.baseData s (baseData s w))

def decodeProfile (s : Layout n) (w : Tensor (Data s)) : ProfileShapeEntry (parameters s) :=
  ShiftEnclosure.decodeProfile s.base.rowShift.shift (RowActuators.shiftTable s.base
    (ShapeCandidate.baseData s.base (AdjointCandidate.baseData s (baseData s w))))

def decodeAdjoint (s : Layout n) (w : Tensor (Data s)) : AdjointShapeEntry (parameters s) :=
  AdjointCandidate.decodeAdjoint s (baseData s w)

def decodeOffset (s : Layout n) (w : Tensor (Data s)) (O : OffsetExpansionEntry (parameters s)) :
    OffsetExpansionEntry (parameters s) :=
  withAffine s.base.rowShift.shift (shapeTable s w) (coefficients s w) O

def decodedData (s : Layout n) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry (parameters s)) (O : OffsetExpansionEntry (parameters s)) :
    CellLayerData (parameters s) C nE nM :=
  withLinksData (AdjointCandidate.decodedData s (baseData s w) reps D count F)
    (coefficients s w) (decodeOffset s w O)

/-- All link equations refer to the packed candidate's profile, adjoint
fields, affine frequencies and pin coefficients. -/
theorem adjointLinks (s : Layout n) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry (parameters s)) (O : OffsetExpansionEntry (parameters s))
    (r : Fin (parameters s) → AdjointDefect.AdjointDefectEntry (parameters s)) :
    AdjointEntryLinks (decodedData s w reps D count F O) (decodeProfile s w) (decodeAdjoint s w)
      (decodeOffset s w O) (defectEntries (decodeProfile s w) (decodeAdjoint s w) (coefficients s w) (decodeOffset s w O) r) :=
  links_of_data _ _ _ _ _ _

end
end AlpogeBuckmaster.Translation.AdjointLinks
