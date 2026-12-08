import Translation.CompactField
import Translation.AdjointCandidate
import Translation.AdjointEnclosure
import Translation.AdjointShape
import Translation.ActuatorSupport
import Translation.DecodedProfileEval
import Translation.FrozenEnclosureCandidate
import Translation.InstanceDataReduction
import Translation.InstantiationCandidate
import Translation.LinkedInstantiation
import Translation.LinkedPotentials
import Translation.OrbitEvaluationField
import Translation.PartialCandidate
import Translation.PotentialEntries
import Translation.ProfileInstantiation
import Translation.ReductionAdjoint
import Translation.ReductionCandidate
import Translation.ReferenceInstantiation
import Translation.ShapeCandidate
import Translation.StepShape
import Breakdown.CertCell.ShapeJetValid
import Breakdown.CertCell.ShapeClosureData
import Breakdown.CertCell.ShapeKeyConj
import Breakdown.CertCell.ShapeKeyFlip
import Breakdown.CellReduction.InstStepPhase
import Breakdown.CellReduction.InstMovedParams

namespace AlpogeBuckmaster.Translation.ProfileField

open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation

theorem givenJets_model_valid (J : GivenJetData) (hJ : IsGivenJetData J) :
    IsTimeFieldData J.model :=
  closureDataValid _ _ (givenJetDataValid J hJ)

theorem compactField_valid (c : Chart) (rs : List CompactMember) (edge)
    (w : (compactField c rs edge).witness) :
    IsCompactTimeFieldData (w.val (vecCoord edge)) (givenJets c (rs.map CompactMember.rep) w.val).model :=
  compactField_of_jet_regularity givenJets_model_valid c rs edge w

theorem compactField_keyEquivariance (c : Chart) (rs : List CompactMember) (edge)
    (w : (compactField c rs edge).witness) (P : ShapeParams) (κ : FieldKey) (σ : ℝ) (y : Space)
    (hκ : κ ∈ (givenJets c (rs.map CompactMember.rep) w.val).model.keys) :
    let D := (givenJets c (rs.map CompactMember.rep) w.val).model
    keyVector P κ.negKey (D.amp κ.negKey) σ y =
        (fun i => starRingEnd ℂ (keyVector P κ (D.amp κ) σ y i)) ∧
      keyVector P κ.flipKey (D.amp κ.flipKey) σ (flipPoint y) =
        flipVec (keyVector P κ (D.amp κ) σ y) := by
  intro D
  have hD := (compactField_valid c rs edge w).field
  exact ⟨keyConjugate P D κ σ y hD hκ, keyFlip_holds P D κ σ y hD hκ⟩

theorem movedShapeParams_valid (c : Chart) (rs : List Member)
    (w : (certificate c rs).witness) (q : Tensor (Vec c.parameters)) :
    IsShapeParams (movedShapeParams c rs w.val q) :=
  have hP := shapeParams_valid c rs w
  have hS := StepPhase.isStepProfile (stepWitness c rs w)
  movedParamsValid_holds _ _ _ hP (stepPhase_holds _ _ _ hP.chartLength_pos hS).1

theorem agreesWithPaper_of_witness (c : Chart) (rs : List Member) (w : (certificate c rs).witness) :
    AgreesWithPaper c rs w.val := by
  intro q σ y i v
  let D := (givenJets c rs w.val).model
  let P := movedShapeParams c rs w.val v
  have hD : IsTimeFieldData D := givenJets_model_valid _ (isGivenJetData_of_witness c rs w)
  refine evaluate_shapeInfoField c rs w v σ y i (fun k hk x => ?_) (fun k hk x => ?_)
  · exact congrFun (keyConjugate P D k σ x hD hk) i
  · have hf := congrFun (keyFlip_holds P D k σ x hD hk) i
    fin_cases i <;> simpa [flipVec, frameSign] using hf

/-- info: 'AlpogeBuckmaster.Translation.ProfileField.compactField_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compactField_valid

/-- info: 'AlpogeBuckmaster.Translation.ProfileField.compactField_keyEquivariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compactField_keyEquivariance

/-- info: 'AlpogeBuckmaster.Translation.ProfileField.movedShapeParams_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms movedShapeParams_valid

/-- info: 'AlpogeBuckmaster.Translation.ProfileField.agreesWithPaper_of_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms agreesWithPaper_of_witness

end AlpogeBuckmaster.Translation.ProfileField

namespace AlpogeBuckmaster.Translation.ShiftEnclosure

open NumericalCertificates Breakdown.CertCell Breakdown.CellLayerSystem ProfileField
open Breakdown.CellReduction.Instantiation

theorem shiftNumbersBounded_checked (s : Layout) (w : (certificate s).witness)
    (D : CellLayerData s.chart.parameters C nE nM) :
    ShiftNumbersBounded (withShiftData s w.val D) (decodeProfile s w.val) (decodeShift s w.val) :=
  shiftNumbersBounded_decodedProfile s w D
    (agreesWithPaper_of_witness _ _ (centreWitness _ _ _ s.arity (familyWitness s w)))
    (fun j => agreesWithPaper_of_witness _ _ (tangentWitness _ _ _ s.arity (familyWitness s w) j))

theorem profileShapeEntry_shiftNumbersBounded_checked (s : Layout) (w : (certificate s).witness)
    (D : CellLayerData s.chart.parameters C nE nM) :
    IsProfileShapeEntry (withProfileData s w.val D) (decodeProfile s w.val) ∧
      ShiftNumbersBounded (withProfileData s w.val D) (decodeProfile s w.val) (decodeShift s w.val) :=
  profileShapeEntry_shiftNumbersBounded_of_witness givenJets_model_valid agreesWithPaper_of_witness s w D

/-- info: 'AlpogeBuckmaster.Translation.ShiftEnclosure.shiftNumbersBounded_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shiftNumbersBounded_checked

/-- info: 'AlpogeBuckmaster.Translation.ShiftEnclosure.profileShapeEntry_shiftNumbersBounded_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms profileShapeEntry_shiftNumbersBounded_checked

end AlpogeBuckmaster.Translation.ShiftEnclosure

namespace AlpogeBuckmaster.Translation.RowShift

open NumericalCertificates Breakdown.CertCell Breakdown.CellLayerSystem ProfileField ShiftEnclosure

theorem rowValues_shiftNumbersBounded_checked (s : RowShift.Layout n) (w : (RowShift.certificate s).witness)
    (D : CellLayerData s.shift.chart.parameters C nE nM) :
    let v := shiftData s w.val
    Instance.IsRowValues
      (CellMesh.decodeMesh s.rows.mesh (RowFamily.meshData s.rows (rowData s w.val)))
      (RowFamily.decodeRows s.rows (rowData s w.val)) s.rows.azimuthOrder
      (packedEntry v 0 ScalarField.rowWeightMax.column) ∧
    ShiftNumbersBounded (withShiftData s.shift v D) (decodeProfile s.shift v) (decodeShift s.shift v) :=
  rowValues_shiftNumbersBounded s w D agreesWithPaper_of_witness

/-- info: 'AlpogeBuckmaster.Translation.RowShift.rowValues_shiftNumbersBounded_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rowValues_shiftNumbersBounded_checked

end AlpogeBuckmaster.Translation.RowShift

namespace AlpogeBuckmaster.Translation.ActuatorSupport

open NumericalCertificates Breakdown.CertCell Breakdown.CertCell.GivenShape ProfileField

theorem actuatorSupportFacts_checked (s : Layout P n k) (w : (certificate s).witness)
    (D : CellLayerData k C nE nM) (F : GivenShapeEntry k)
    (mesh : D.mesh = CellMesh.decodeMesh s.mesh ((s.walls.eval (.cons w.val .nil)).get .here)) :
    ActuatorSupportFacts (withActuators s w.val D F) (shapeEntry s w.val F) (supportRadius s w.val) :=
  actuatorSupportFacts givenJets_model_valid s w D F mesh

/-- info: 'AlpogeBuckmaster.Translation.ActuatorSupport.actuatorSupportFacts_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actuatorSupportFacts_checked

end AlpogeBuckmaster.Translation.ActuatorSupport

namespace AlpogeBuckmaster.Translation.RowActuators

open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation Breakdown.CellLayerSystem ProfileField

theorem partialCandidate_checked (s : Layout n) (w : (certificate s).witness)
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry s.rowShift.shift.chart.parameters) (N : CoerciveNumbers) :
    let d := partialData s w.val D count F
    let v := shiftTable s w.val
    let p := ShiftEnclosure.decodeProfile s.rowShift.shift v
    let ν := ShiftEnclosure.withCoercivityNumbers s.rowShift.shift v N
    d.azimuthOrder = 19 ∧
    Instance.IsRowInstance d (RowInstance.weightCap s.rowShift (rowData s w.val)) ∧
    ActuatorSupportFacts d (ActuatorSupport.shapeEntry (supportLayout s) w.val F)
      (ActuatorSupport.supportRadius (supportLayout s) w.val) ∧
    IsProfileShapeEntry d p ∧ ShiftNumbersBounded d p (ShiftEnclosure.decodeShift s.rowShift.shift v) ∧
    Real.sqrt ((1 + ν.epsSup + ν.epsGradSup / Real.sqrt d.cert.weight)^2 / d.coercivity +
      ν.ratio / (d.pieces 0).cμ) / Real.sqrt d.coercivity ≤ d.cert.coerciveL2 ∧
    Real.sqrt (d.pinWeight / d.coercivity) ≤ d.cert.coercivePin :=
  partialCandidate_of_witness givenJets_model_valid agreesWithPaper_of_witness s w D count F N

/-- info: 'AlpogeBuckmaster.Translation.RowActuators.partialCandidate_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partialCandidate_checked

end AlpogeBuckmaster.Translation.RowActuators

namespace AlpogeBuckmaster.Translation.ShapeCandidate

open NumericalCertificates
open RowActuators (Layout)
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation Breakdown.CellLayerSystem ProfileField

theorem shapeCandidate_checked (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry s.rowShift.shift.chart.parameters) (N : CoerciveNumbers) :
    let d := decodedData s w.val reps D count F
    let b := baseData s w.val
    let v := RowActuators.shiftTable s b
    let p := ShiftEnclosure.decodeProfile s.rowShift.shift v
    let ν := ShiftEnclosure.withCoercivityNumbers s.rowShift.shift v N
    d.azimuthOrder = 19 ∧
    Instance.IsRowInstance d (RowInstance.weightCap s.rowShift (RowActuators.rowData s b)) ∧
    ActuatorSupportFacts d (ActuatorSupport.shapeEntry (RowActuators.supportLayout s) b F)
      (ActuatorSupport.supportRadius (RowActuators.supportLayout s) b) ∧
    ShapeValuesFacts d ∧
    IsProfileShapeEntry d p ∧ ShiftNumbersBounded d p (ShiftEnclosure.decodeShift s.rowShift.shift v) ∧
    Real.sqrt ((1 + ν.epsSup + ν.epsGradSup / Real.sqrt d.cert.weight)^2 / d.coercivity +
      ν.ratio / (d.pieces 0).cμ) / Real.sqrt d.coercivity ≤ d.cert.coerciveL2 ∧
    Real.sqrt (d.pinWeight / d.coercivity) ≤ d.cert.coercivePin :=
  shapeCandidate_of_witness givenJets_model_valid agreesWithPaper_of_witness s w reps D count F N

/-- info: 'AlpogeBuckmaster.Translation.ShapeCandidate.shapeCandidate_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shapeCandidate_checked

end AlpogeBuckmaster.Translation.ShapeCandidate

namespace AlpogeBuckmaster.Translation.AdjointShape

open NumericalCertificates Breakdown.CertCell Breakdown.CellReduction.Instantiation ProfileField

theorem isAdjointShapeEntry_checked (s : Layout k) (w : (certificate s).witness)
    (D : CellLayerData k C nE nM) (azimuth : ProfileKey.azimuthOrder = D.azimuthOrder) :
    IsAdjointShapeEntry (withAdjointData s w.val D) (decode s w.val) :=
  isAdjointShapeEntry_of_witness givenJets_model_valid s w D azimuth

/-- info: 'AlpogeBuckmaster.Translation.AdjointShape.isAdjointShapeEntry_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isAdjointShapeEntry_checked

end AlpogeBuckmaster.Translation.AdjointShape

namespace AlpogeBuckmaster.Translation.AdjointCandidate

open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation Breakdown.CellLayerSystem ProfileField

theorem adjointCandidate_checked (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.base.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry s.base.rowShift.shift.chart.parameters) (N : CoerciveNumbers) :
    let d := decodedData s w.val reps D count F
    let b := ShapeCandidate.baseData s.base (baseData s w.val)
    let v := RowActuators.shiftTable s.base b
    let p := ShiftEnclosure.decodeProfile s.base.rowShift.shift v
    let ν := ShiftEnclosure.withCoercivityNumbers s.base.rowShift.shift v N
    let cap := RowInstance.weightCap s.base.rowShift (RowActuators.rowData s.base b)
    CellConstants.Holds d cap ∧ d.azimuthOrder = 19 ∧ Instance.IsRowInstance d cap ∧
    ActuatorSupportFacts d (ActuatorSupport.shapeEntry (RowActuators.supportLayout s.base) b F)
      (ActuatorSupport.supportRadius (RowActuators.supportLayout s.base) b) ∧
    ShapeValuesFacts d ∧ IsProfileShapeEntry d p ∧ IsAdjointShapeEntry d (decodeAdjoint s w.val) ∧
    ShiftNumbersBounded d p (ShiftEnclosure.decodeShift s.base.rowShift.shift v) ∧
    Real.sqrt ((1 + ν.epsSup + ν.epsGradSup / Real.sqrt d.cert.weight)^2 / d.coercivity +
      ν.ratio / (d.pieces 0).cμ) / Real.sqrt d.coercivity ≤ d.cert.coerciveL2 ∧
    Real.sqrt (d.pinWeight / d.coercivity) ≤ d.cert.coercivePin :=
  adjointCandidate_of_witness givenJets_model_valid agreesWithPaper_of_witness s w reps D count F N

/-- info: 'AlpogeBuckmaster.Translation.AdjointCandidate.adjointCandidate_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adjointCandidate_checked

end AlpogeBuckmaster.Translation.AdjointCandidate

namespace AlpogeBuckmaster.Translation.InstantiationCandidate

open NumericalCertificates Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem ProfileField

theorem instantiationCandidate_checked (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.base.base.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry s.base.base.rowShift.shift.chart.parameters) (N : CoerciveNumbers) :
    Facts s w.val (decodedData s w.val reps D count F) F N (decodePressure s w.val) :=
  instantiationCandidate_of_witness givenJets_model_valid agreesWithPaper_of_witness s w reps D count F N

/-- info: 'AlpogeBuckmaster.Translation.InstantiationCandidate.instantiationCandidate_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms instantiationCandidate_checked

end AlpogeBuckmaster.Translation.InstantiationCandidate

namespace AlpogeBuckmaster.Translation.LinkedInstantiation

open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation ProfileField
open InstantiationCandidate (Layout)

theorem linkedInstantiation_checked (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry (parameters s)) (N : CoerciveNumbers) (O : OffsetExpansionEntry (parameters s))
    (r : Fin (parameters s) → AdjointDefect.AdjointDefectEntry (parameters s)) :
    Facts s w.val (decodedData s w.val reps D count F O) F N
      (InstantiationCandidate.decodePressure s (baseData s w.val)) (decodeOffset s w.val O) (decodeDefects s w.val O r) :=
  linkedInstantiation_of_witness givenJets_model_valid agreesWithPaper_of_witness s w reps D count F N O r

/-- info: 'AlpogeBuckmaster.Translation.LinkedInstantiation.linkedInstantiation_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms linkedInstantiation_checked

end AlpogeBuckmaster.Translation.LinkedInstantiation

namespace AlpogeBuckmaster.Translation.PotentialEntry

open NumericalCertificates ProfileField Breakdown.CertCell
open Breakdown.AdjointDefect Breakdown.PotentialShape Breakdown.CellLayerSystem

theorem potentialEntriesBounded_checked (s : Layout P n k) (w : (certificate s).witness)
    (D : CellLayerData k C nE nM) (mesh : D.mesh = decodedMesh s w.val)
    (active : D.cert.adjointSet ⊆ s.active) (r : Fin k → AdjointDefectEntry k) :
    PotentialEntriesBounded (withPinData s w.val D mesh) (decode s w.val D.azimuthOrder)
      (withPotentials (decode s w.val D.azimuthOrder) r) :=
  potentialEntriesBounded_of_witness givenJets_model_valid s w D mesh active r

/-- info: 'AlpogeBuckmaster.Translation.PotentialEntry.potentialEntriesBounded_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms potentialEntriesBounded_checked

end AlpogeBuckmaster.Translation.PotentialEntry

namespace AlpogeBuckmaster.Translation.AdjointEnclosure

open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation CertReduction MeasureTheory ProfileField

theorem adjointEnclosure_checked (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (count s) C nE nM) (countEq : D.mesh.count = n) (F : GivenShapeEntry (count s)) :
    let d := decodedData s w.val reps D countEq F
    IsAdjointShapeEntry d (AdjointCandidate.decodeAdjoint s.base (baseData s w.val)) ∧
    AdjointQuadraticBounded d.cert (quadraticNumbers s w.val) ∧
    (∀ j ∈ d.cert.adjointSet, ∀ q ∈ d.cert.params, ∀ σ,
      (∫⁻ y, ENNReal.ofReal (‖d.cert.adjoint j q σ y‖ ^ 2)) ≤ ENNReal.ofReal (d.cert.adjointL2 j ^ 2)) ∧
    (∀ j ∈ d.cert.adjointSet, 0 ≤ d.cert.adjointL2 j) := by
  intro d
  exact ⟨isAdjointShapeEntry_of_witness givenJets_model_valid s w reps D countEq F,
    adjointQuadraticBounded_of_witness agreesWithPaper_of_witness s w reps D countEq F,
    adjoint_l2 agreesWithPaper_of_witness s w reps D countEq F⟩

/-- info: 'AlpogeBuckmaster.Translation.AdjointEnclosure.adjointEnclosure_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adjointEnclosure_checked

end AlpogeBuckmaster.Translation.AdjointEnclosure

namespace AlpogeBuckmaster.Translation.ReferenceInstantiation

open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem ProfileField
open InstantiationCandidate (Layout)

theorem referenceInstantiation_checked (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.base.base.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (X : Instance.InstanceData s.base.base.rowShift.shift.chart.parameters C nE nM) (N : CoerciveNumbers) :
    let d := decodedData s w.val reps D count
    let x := instanceData s w.val X
    (∃ F S Hs, IsScaledJetEntry d x F S ∧ ActuatorSupportFacts d F Hs) ∧
    InstantiationCandidate.Facts s (baseData s w.val) d (shape s w.val) N
      (InstantiationCandidate.decodePressure s (baseData s w.val)) :=
  referenceInstantiation_of_witness givenJets_model_valid agreesWithPaper_of_witness s w reps D count X N

/-- info: 'AlpogeBuckmaster.Translation.ReferenceInstantiation.referenceInstantiation_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms referenceInstantiation_checked

end AlpogeBuckmaster.Translation.ReferenceInstantiation

namespace AlpogeBuckmaster.Translation.ReductionCandidate

open NumericalCertificates Breakdown.CertCell Breakdown.CellLayerSystem ProfileField
open InstantiationCandidate (Layout)

theorem exists_partialChecks_checked
    (s : Layout n) (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) C nE nM)
    (count : D.mesh.count = n) (X : Instance.InstanceData (parameters s) C nE nM)
    (N : CoerciveNumbers) (B : ReductionEntries (parameters s)) (valid : (certificate s).Valid) :
    ∃ (d : CellLayerData (parameters s) C nE nM) (x : Instance.InstanceData (parameters s) C nE nM)
      (ν : CoerciveNumbers) (b : ReductionEntries (parameters s)), PartialChecks d x ν b :=
  exists_partialChecks_of_valid givenJets_model_valid agreesWithPaper_of_witness s reps D count X N B valid

/-- info: 'AlpogeBuckmaster.Translation.ReductionCandidate.exists_partialChecks_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_partialChecks_checked

end AlpogeBuckmaster.Translation.ReductionCandidate

namespace AlpogeBuckmaster.Translation.LinkedPotentials

open NumericalCertificates Breakdown.CertCell Breakdown.CellLayerSystem ProfileField

theorem checks_checked (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n)
    (X : Instance.InstanceData (parameters s) C nE nM) (N : CoerciveNumbers) (B : ReductionEntries (parameters s)) :
    Checks (decodedData s w.val reps D count B)
      (ReferenceInstantiation.instanceData s.base (ReductionCandidate.reference s.base (baseData s w.val)) X)
      (ReductionCandidate.numbers s.base (baseData s w.val) N) (reduction s w.val B) :=
  checks_of_witness givenJets_model_valid agreesWithPaper_of_witness s w reps D count X N B

/-- info: 'AlpogeBuckmaster.Translation.LinkedPotentials.checks_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checks_checked

end AlpogeBuckmaster.Translation.LinkedPotentials

namespace AlpogeBuckmaster.Translation.FrozenEnclosureCandidate

open NumericalCertificates Breakdown.CertCell Breakdown.CellLayerSystem ProfileField

theorem checks_checked (s : LinkedPotentials.Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n)
    (X : Instance.InstanceData (parameters s) C nE nM) (N : CoerciveNumbers) (B : ReductionEntries (parameters s)) :
    Checks (decodedData s w.val reps D count B) (instanceData s w.val X) (numbers s w.val N) (reduction s w.val B) :=
  checks_of_witness givenJets_model_valid agreesWithPaper_of_witness s w reps D count X N B

/-- info: 'AlpogeBuckmaster.Translation.FrozenEnclosureCandidate.checks_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checks_checked

end AlpogeBuckmaster.Translation.FrozenEnclosureCandidate

namespace AlpogeBuckmaster.Translation.ReductionAdjoint

open NumericalCertificates Breakdown.CertCell Breakdown.CellLayerSystem ProfileField

theorem exists_checks_checked
    (s : Layout n) (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) C nE nM)
    (count : D.mesh.count = n) (X : Instance.InstanceData (parameters s) C nE nM)
    (N : CoerciveNumbers) (B : ReductionEntries (parameters s)) (valid : (certificate s).Valid) :
    ∃ (d : CellLayerData (parameters s) C nE nM) (x : Instance.InstanceData (parameters s) C nE nM)
      (ν : CoerciveNumbers) (b : ReductionEntries (parameters s)), Checks d x ν b :=
  exists_checks_of_valid givenJets_model_valid agreesWithPaper_of_witness s reps D count X N B valid

/-- info: 'AlpogeBuckmaster.Translation.ReductionAdjoint.exists_checks_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_checks_checked

end AlpogeBuckmaster.Translation.ReductionAdjoint

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction

open NumericalCertificates Breakdown.CertCell Breakdown.CellLayerSystem ProfileField

attribute [local irreducible] certificate decodedData instanceData ReductionAdjoint.numbers ReductionAdjoint.reduction

theorem exists_instance_checked
    (s : Layout n width c nE nM) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) (Fin c) nE nM) (count : D.mesh.count = n)
    (N : CoerciveNumbers) (B : ReductionEntries (parameters s)) (valid : (certificate s).Valid) :
    ∃ (w : (certificate s).witness)
      (d : CellLayerData (parameters s) (Fin c) nE nM)
      (X : Instance.InstanceData (parameters s) (Fin c) nE nM)
      (ν : CoerciveNumbers) (b : ReductionEntries (parameters s)),
      d = decodedData s w.val reps D count B ∧ X = instanceData s w.val ∧
      ν = ReductionAdjoint.numbers s.base (root s w.val) N ∧
      b = ReductionAdjoint.reduction s.base (root s w.val) B ∧
      ReductionAdjoint.Checks d X ν b ∧ Instance.IsInstanceEntry d X ∧
      Bridge.IsModeClass d.cert.symmetries d.azimuthOrder := by
  obtain ⟨data, pass⟩ := valid
  let w : (certificate s).witness := ⟨data, pass⟩
  have checks := instance_of_witness givenJets_model_valid agreesWithPaper_of_witness s w reps D count N B
  exact ⟨w, decodedData s w.val reps D count B, instanceData s w.val,
    ReductionAdjoint.numbers s.base (root s w.val) N, ReductionAdjoint.reduction s.base (root s w.val) B,
    rfl, rfl, rfl, rfl, checks⟩

/-- info: 'AlpogeBuckmaster.Translation.InstanceData.Reduction.exists_instance_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_instance_checked

end AlpogeBuckmaster.Translation.InstanceData.Reduction
