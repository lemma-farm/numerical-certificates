import Translation.CompactField
import Translation.AdjointShape
import Translation.ActuatorSupport
import Translation.DecodedProfileEval
import Translation.OrbitEvaluationField
import Translation.PartialCandidate
import Translation.ProfileInstantiation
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
