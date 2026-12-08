import Certificate.ReductionCandidate
import Translation.ReferenceInstantiationData
import Translation.LinkedInstantiation

namespace AlpogeBuckmaster.Translation.ReductionCandidate
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation Breakdown.CellLayerSystem
open InstantiationCandidate (Layout)
noncomputable section

def reference (s : Layout n) (w : Tensor (Data s)) :=
  AppendBlock.baseData (linksWidth s) w

def core (s : Layout n) (w : Tensor (Data s)) :=
  ReferenceInstantiation.baseData s (reference s w)

def links (s : Layout n) (w : Tensor (Data s)) :=
  AppendBlock.blockData (width s) w

def reduction (s : Layout n) (w : Tensor (Data s)) (B : ReductionEntries (parameters s)) :
    ReductionEntries (parameters s) :=
  let b := core s w
  let p := InstantiationCandidate.profile s b
  let z := AdjointCandidate.decodeAdjoint s.base (InstantiationCandidate.baseData s b)
  let c := links s w
  let o := AdjointLinks.withAffine s.base.base.rowShift.shift (LinkedInstantiation.freqTable s b) c B.offset
  { B with
    profile := p
    pressure := InstantiationCandidate.decodePressure s b
    adjointFields := z
    shift := ShiftEnclosure.decodeShift s.base.base.rowShift.shift (InstantiationCandidate.shiftTable s b)
    offset := o
    adjointDefect := AdjointLinks.defectEntries p z c o B.adjointDefect }

def numbers (s : Layout n) (w : Tensor (Data s)) (N : CoerciveNumbers) :=
  ShiftEnclosure.withCoercivityNumbers s.base.base.rowShift.shift (InstantiationCandidate.shiftTable s (core s w)) N

def decodedData (s : Layout n) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) :=
  AdjointLinks.withLinksData (ReferenceInstantiation.dataWithPressure s (reference s w) reps D count
    (InstantiationCandidate.decodePressure s (core s w)))
    (links s w) (reduction s w B).offset

/-- Six outer checks and the scaled-reference clause use these same four paper
records. The remaining cell-calculus, tree and assembly data play no role here. -/
structure PartialChecks (D : CellLayerData k C nE nM) (X : Instance.InstanceData k C nE nM)
    (N : CoerciveNumbers) (B : ReductionEntries k) : Prop where
  azimuth : D.azimuthOrder = 19
  given_shape : ∃ F S Hs, IsScaledJetEntry D X F S ∧ ActuatorSupportFacts D F Hs
  shape_valueSets : ShapeValuesFacts D
  coerciveL2_ge : Real.sqrt ((1 + N.epsSup + N.epsGradSup / Real.sqrt D.cert.weight)^2 / D.coercivity +
    N.ratio / (D.pieces 0).cμ) / Real.sqrt D.coercivity ≤ D.cert.coerciveL2
  coercivePin_ge : Real.sqrt (D.pinWeight / D.coercivity) ≤ D.cert.coercivePin
  instantiation : InstantiationBounded D B.profile B.pressure B.adjointFields
  shift_numbers : CellLayerSystem.ShiftNumbersBounded D B.profile B.shift
  adjoint_links : AdjointEntryLinks D B.profile B.adjointFields B.offset B.adjointDefect
  cell_constants : CellConstants.Holds D X.rowWeightMax
  row_instance : Instance.IsRowInstance D X.rowWeightMax

theorem given_withLinks (D : CellLayerData k C nE nM) (X : Instance.InstanceData k C nE nM)
    (c : Tensor (AdjointLinks.Coefficients k)) (O : OffsetExpansionEntry k)
    (h : ∃ F S Hs, IsScaledJetEntry D X F S ∧ ActuatorSupportFacts D F Hs) :
    ∃ F S Hs, IsScaledJetEntry (AdjointLinks.withLinksData D c O) X F S ∧
      ActuatorSupportFacts (AdjointLinks.withLinksData D c O) F Hs := by
  obtain ⟨F,S,Hs,h,a⟩ := h
  exact ⟨F,S,Hs,⟨h.jets,h.model_eq,h.params_valid,h.actuatorParams_valid,h.actuators_valid,
    h.azimuth_eq,h.actuatorAzimuth_eq,h.given_eq,h.givenHess_eq,h.labels_cover,h.labels_symm,
    h.actuator_eq,h.actuatorModes_eq⟩,
    ⟨a.actuator_eq,a.actuatorParams_valid,a.actuators_valid,a.edge_break,a.radius_le,a.mesh_covers⟩⟩

end
end AlpogeBuckmaster.Translation.ReductionCandidate
