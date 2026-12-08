import Certificate.LinkedInstantiation
import Translation.AdjointLinks
import Translation.InstantiationCandidate

namespace AlpogeBuckmaster.Translation.LinkedInstantiation
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation
open InstantiationCandidate (Layout)
noncomputable section

def baseData (s : Layout n) (w : Tensor (Data s)) : Tensor (InstantiationCandidate.Data s) :=
  AppendBlock.baseData (AdjointLinks.coefficientWidth (parameters s)) w

def coefficients (s : Layout n) (w : Tensor (Data s)) : Tensor (AdjointLinks.Coefficients (parameters s)) :=
  AppendBlock.blockData (prefixWidth s) w

def baseWitness (s : Layout n) (w : (certificate s).witness) : (InstantiationCandidate.certificate s).witness :=
  AppendBlock.baseWitness (InstantiationCandidate.certificate s) (AdjointLinks.coefficientBlock (parameters s)) w

def freqTable (s : Layout n) (b : Tensor (InstantiationCandidate.Data s)) :
    Tensor (ShapeValues.Data s.base.base.rowShift.shift) :=
  ShapeCandidate.shapeData s.base.base (AdjointCandidate.baseData s.base (InstantiationCandidate.baseData s b))

def decodeOffset (s : Layout n) (w : Tensor (Data s)) (O : OffsetExpansionEntry (parameters s)) :=
  AdjointLinks.withAffine s.base.base.rowShift.shift (freqTable s (baseData s w)) (coefficients s w) O

def decodeDefects (s : Layout n) (w : Tensor (Data s)) (O : OffsetExpansionEntry (parameters s))
    (r : Fin (parameters s) → AdjointDefect.AdjointDefectEntry (parameters s)) :=
  AdjointLinks.defectEntries (InstantiationCandidate.profile s (baseData s w))
    (AdjointCandidate.decodeAdjoint s.base (InstantiationCandidate.baseData s (baseData s w)))
    (coefficients s w) (decodeOffset s w O) r

def decodedData (s : Layout n) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry (parameters s)) (O : OffsetExpansionEntry (parameters s)) :=
  AdjointLinks.withLinksData (InstantiationCandidate.decodedData s (baseData s w) reps D count F)
    (coefficients s w) (decodeOffset s w O)

/-- The six paper clauses and their row, actuator and fixed-constant
subconditions hold for one decoded data record. -/
structure Facts (s : Layout n) (w : Tensor (Data s)) (d : CellLayerData (parameters s) C nE nM)
    (F : GivenShapeEntry (parameters s)) (N : CoerciveNumbers)
    (pr : PressureShapeEntry (parameters s)) (O : OffsetExpansionEntry (parameters s))
    (r : Fin (parameters s) → AdjointDefect.AdjointDefectEntry (parameters s)) : Prop where
  base : InstantiationCandidate.Facts s (baseData s w) d F N pr
  adjoint_links : AdjointEntryLinks d (InstantiationCandidate.profile s (baseData s w))
    (AdjointCandidate.decodeAdjoint s.base (InstantiationCandidate.baseData s (baseData s w))) O r

theorem base_period (s : Layout n) (b : Tensor (InstantiationCandidate.Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry (parameters s)) :
    (InstantiationCandidate.decodedData s b reps D count F).cert.period =
      ShapeValues.periodAt s.base.base.rowShift.shift (freqTable s b) := by
  let adj := InstantiationCandidate.baseData s b
  let shape := AdjointCandidate.baseData s.base adj
  let t := s.base.base.rowShift.shift
  let W := InstantiationCandidate.withPressure D (InstantiationCandidate.profile s b)
    (InstantiationCandidate.decodePressure s b)
  let A := AdjointShape.withAdjointData (AdjointCandidate.adjointLayout s.base)
    (AdjointCandidate.adjointData s.base adj) W
  exact (RowActuators.partialData_shapeFields s.base.base (ShapeCandidate.baseData s.base.base shape)
    (ShapeValues.withShapeValues t (freqTable s b) reps A) count F).2.1

private def replaceLinkFields (D : CellLayerData k C nE nM) (period : (Fin k → ℝ) → ℝ)
    (multiplier : (Fin k → ℝ) → Fin k → ℝ) (offset : Fin k → ℝ)
    (coupling : (Fin k → ℝ) → Matrix (Fin k) (Fin k) ℝ) :=
  {D with cert := {D.cert with
    period := period
    multiplier := multiplier
    adjointOffset := offset
    coupling := coupling}}

private theorem keep_link_fields (s : Layout n) (b : Tensor (InstantiationCandidate.Data s))
    (D : CellLayerData (parameters s) C nE nM) (F : GivenShapeEntry (parameters s))
    (N : CoerciveNumbers) (pr : PressureShapeEntry (parameters s))
    (m : (Fin (parameters s) → ℝ) → Fin (parameters s) → ℝ) (o : Fin (parameters s) → ℝ)
    (c : (Fin (parameters s) → ℝ) → Matrix (Fin (parameters s)) (Fin (parameters s)) ℝ)
    (h : InstantiationCandidate.Facts s b D F N pr) :
    InstantiationCandidate.Facts s b (replaceLinkFields D D.cert.period m o c) F N pr := by
  let hc := h.constants
  let hr := h.rows
  let ha := h.actuators
  let hv := h.shape_valueSets
  let hp := h.instantiation.1
  let hpr := h.instantiation.2.1
  let hz := h.instantiation.2.2
  let hs := h.shift_numbers
  refine ⟨?_,h.azimuth,?_,?_,?_,?_,?_,h.coerciveL2_ge,h.coercivePin_ge⟩
  · exact ⟨hc.weightFn_eq,hc.coercivity_eq,hc.pinWeight_eq,hc.mesh_valid,hc.azimuth_ge,hc.rowWeightMax_eq⟩
  · exact ⟨hr.values,hr.rowField_eq,hr.rowWeight_eq,hr.coercivity_pos,hr.rowBound_nonneg,hr.rowBound_ge⟩
  · exact ⟨ha.actuator_eq,ha.actuatorParams_valid,ha.actuators_valid,ha.edge_break,ha.radius_le,ha.mesh_covers⟩
  · exact ⟨hv.period_pos,hv.weight_pos,hv.weight_const,hv.harmonics_neg,hv.harmonics_zero,
      hv.harmonics_flip,hv.labels_in⟩
  · exact ⟨⟨hp.params_valid,hp.step_valid,hp.centre_valid,hp.centreOrigin_valid,hp.tangent_valid,
      hp.tangentOrigin_valid,hp.azimuth_eq,hp.profile_eq,hp.profileSecondDeriv_eq,hp.target_eq⟩,
      ⟨hpr.centre_valid,hpr.tangent_valid,hpr.pressureGrad_eq⟩,
      ⟨hz.params_valid,hz.azimuth_eq,hz.field_valid,hz.highOrder_ge,hz.adjoint_eq⟩⟩
  · exact ⟨hs.centreSup_nonneg,hs.centreGrad_nonneg,hs.boxSup_nonneg,hs.boxGrad_nonneg,
      hs.centre_sup,hs.box_sup,hs.centre_grad,hs.box_grad,hs.gap_sum,hs.shift_sum⟩

/-- The link installer preserves the inherited predicates when its affine
period is the already certified period. -/
theorem keep_facts (s : Layout n) (b : Tensor (InstantiationCandidate.Data s))
    (D : CellLayerData (parameters s) C nE nM) (F : GivenShapeEntry (parameters s))
    (N : CoerciveNumbers) (pr : PressureShapeEntry (parameters s))
    (c : Tensor (AdjointLinks.Coefficients (parameters s))) (O : OffsetExpansionEntry (parameters s))
    (h : InstantiationCandidate.Facts s b D F N pr)
    (period : (AdjointLinks.withLinksData D c O).cert.period = D.cert.period) :
    InstantiationCandidate.Facts s b (AdjointLinks.withLinksData D c O) F N pr := by
  let A := Offset.withOffsetData D.cert O
  let coupling : (Fin (parameters s) → ℝ) → Matrix (Fin (parameters s)) (Fin (parameters s)) ℝ :=
    fun _ j l => AdjointLinks.pinCoef c j l
  have fields : AdjointLinks.withLinksData D c O = replaceLinkFields D A.period A.multiplier A.adjointOffset coupling := by
    simp only [AdjointLinks.withLinksData,replaceLinkFields,A,coupling,Offset.withOffsetData]
  have same : A.period = D.cert.period := by
    simpa only [AdjointLinks.withLinksData,A] using period
  rw [fields,same]
  exact keep_link_fields s b D F N pr A.multiplier A.adjointOffset coupling h

/-- A single packed candidate supplies the affine frequencies and all six
top-level clauses, including the pressure and adjoint links. -/
theorem linkedInstantiation_of_witness
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry (parameters s)) (N : CoerciveNumbers) (O : OffsetExpansionEntry (parameters s))
    (r : Fin (parameters s) → AdjointDefect.AdjointDefectEntry (parameters s)) :
    Facts s w.val (decodedData s w.val reps D count F O) F N
      (InstantiationCandidate.decodePressure s (baseData s w.val)) (decodeOffset s w.val O) (decodeDefects s w.val O r) := by
  let b := baseData s w.val
  let B := InstantiationCandidate.decodedData s b reps D count F
  let c := coefficients s w.val
  let A := decodeOffset s w.val O
  let checked : (InstantiationCandidate.certificate s).witness := ⟨b,(baseWitness s w).property⟩
  have facts := InstantiationCandidate.instantiationCandidate_of_witness regularity agree s checked reps D count F N
  have period : (AdjointLinks.withLinksData B c A).cert.period = B.cert.period :=
    (funext (AdjointLinks.period_withAffine s.base.base.rowShift.shift (freqTable s b) c O B)).trans
      (base_period s b reps D count F).symm
  exact ⟨keep_facts s b B F N _ c A facts period,AdjointLinks.links_of_data B _ _ c A r⟩

end
end AlpogeBuckmaster.Translation.LinkedInstantiation
