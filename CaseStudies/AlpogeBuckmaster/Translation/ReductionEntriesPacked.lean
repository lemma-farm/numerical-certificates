import Translation.AdjointDefectScalars
import Translation.OffsetEnclosureReduction

namespace AlpogeBuckmaster.Translation.ReductionEntriesPacked
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation Breakdown.AdjointDefect
open PotentialEntry (read)

noncomputable section

abbrev count (s : ReductionAdjoint.Layout n) := ReductionAdjoint.parameters s

/-- The offset-extended reduction and all defect row scalars are views of
the common parent tensor. -/
structure Layout (P : TensorTy) (s : ReductionAdjoint.Layout n) (m : ℕ) where
  reduction : TensorMap [P] [ReductionOffset.Data s m]
  defect : AdjointDefectScalars.Layout P (count s)

abbrev offsetWidth (s : ReductionAdjoint.Layout n) (m : ℕ) :=
  ReductionOffset.width s + OffsetEnclosure.blockWidth (count s) m

abbrev Data (s : ReductionAdjoint.Layout n) (m : ℕ) :=
  AdjointDefectScalars.Data (offsetWidth s m) (count s)

def packedLayout (s : ReductionAdjoint.Layout n) (m : ℕ) : Layout (Data s m) s m where
  reduction := AppendBlock.prefixMap (offsetWidth s m) (AdjointDefectScalars.width (count s))
  defect := AdjointDefectScalars.packedLayout (offsetWidth s m) (count s)

private def offset (s : ReductionAdjoint.Layout n) (m : ℕ) (w : Tensor (ReductionOffset.Data s m)) :
    OffsetExpansionEntry (count s) :=
  let r := s.base.base
  let q := ReductionAdjoint.reductionData s (ReductionOffset.baseData s m w)
  let freq := LinkedInstantiation.freqTable r (ReductionCandidate.core r q)
  let c := ReductionCandidate.links r q
  let a := OffsetEnclosure.extensionData r m (ReductionOffset.reductionView s) w
  let shift := OffsetEnclosure.shiftLayout r
  { freqCentre := ShapeValues.frequencyCentre shift freq
    freqTangent := ShapeValues.frequencyTangent shift freq
    multCentre := AdjointLinks.multCentre c
    multTangent := AdjointLinks.multTangent c
    offsetCentre j := OffsetEnclosure.pairingValue r m a j .centre 0
    offsetLinear j i := OffsetEnclosure.pairingValue r m a j (.linear i) 0
    offsetQuad j i h := OffsetEnclosure.pairingValue r m a j (.quadratic i h) 0
    centreErr j := OffsetEnclosure.pairingValue r m a j .centre 1
    linearErr j i := OffsetEnclosure.pairingValue r m a j (.linear i) 1
    quadErr j i h := OffsetEnclosure.pairingValue r m a j (.quadratic i h) 1
    farDefect := OffsetEnclosure.tailBound r m a 0
    farAdjoint j := OffsetEnclosure.tailBound r m a j.val.succ }

private def unfittedRow (l : AdjointDefectScalars.Layout P k) (w : Tensor P)
    (R : ProfileShapeEntry k) (Z : AdjointShapeEntry k) (O : OffsetExpansionEntry k)
    (c : Tensor (AdjointLinks.Coefficients k)) (p : PotentialEntries k) (j : Fin k) :
    AdjointDefectEntry k where
  field := shapeInfoField Z.params (Z.field j)
  pinCoef := AdjointLinks.pinCoef c j
  pins := p.pins.pinData
  centre := profileCentreAt R
  centrePeriod := O.freqCentre⁻¹
  periodRate := O.freqTangent
  fittedSet := ∅
  fitted := fun _ _ _ => 0
  free := profileTangentAt R
  centrePotential := (p.series j).toPotentialData (p.params j)
  fittedPotential := fun _ => ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩
  centreNumbers := AdjointDefectScalars.centreNumbers l w j
  fittedNumbers := fun _ => ⟨0,0,0,0⟩
  coordBound := AdjointDefectScalars.coordBound l w j
  freeWeight := AdjointDefectScalars.freeWeight l w j
  freeValue := AdjointDefectScalars.cap l w j .freeValue
  freeDual := AdjointDefectScalars.cap l w j .freeDual
  timeDual := AdjointDefectScalars.cap l w j .timeDual
  pinError := AdjointDefectScalars.cap l w j .pinError
  pinRound := AdjointDefectScalars.cap l w j .pinRound
  pinCoefNorm := AdjointDefectScalars.cap l w j .pinCoefNorm

/-- Every used reduction entry is decoded from the packed views. The three
fitted-only fields are zero because the link decoder fixes an empty fitted set. -/
def decode {s : ReductionAdjoint.Layout n} {m : ℕ} (l : Layout P s m)
    (w : Tensor P) : ReductionEntries (count s) :=
  let raw := read l.reduction w
  let root := ReductionOffset.baseData s m raw
  let frozen := ReductionAdjoint.baseData s root
  let q := ReductionAdjoint.reductionData s root
  let r := s.base.base
  let core := ReductionCandidate.core r q
  let R := InstantiationCandidate.profile r core
  let Z := AdjointCandidate.decodeAdjoint r.base (InstantiationCandidate.baseData r core)
  let O := offset s m raw
  let p := LinkedPotentials.potentials s.base (FrozenEnclosureCandidate.potentialData s.base frozen)
  { profile := R
    pressure := InstantiationCandidate.decodePressure r core
    adjointFields := Z
    offset := O
    shift := ShiftEnclosure.decodeShift (OffsetEnclosure.shiftLayout r) (InstantiationCandidate.shiftTable r core)
    modelForm := FrozenEnclosureCandidate.modelNumbers s.base frozen
    adjointQuad := AdjointEnclosure.quadraticNumbers (ReductionAdjoint.enclosure s) (ReductionAdjoint.enclosureData s root)
    adjointDefect := unfittedRow l.defect w R Z O (ReductionCandidate.links r q) p
    potentials := p }

/-- Reinstalling all older packed layers produces the same entries. -/
theorem reduction_eq {s : ReductionAdjoint.Layout n} {m : ℕ} (l : Layout P s m)
    (w : Tensor P) :
    ReductionOffset.reduction s m (read l.reduction w) (decode l w) = decode l w := rfl

def decodedData {s : ReductionAdjoint.Layout n} {m : ℕ} (l : Layout P s m)
    (w : Tensor P) (reps : Finset (ℤ × ℤ)) (D : CellLayerData (count s) C nE nM)
    (cells : D.mesh.count = n) : CellLayerData (count s) C nE nM :=
  ReductionOffset.decodedData s m (read l.reduction w) reps
    (AdjointDefectScalars.withTotals l.defect w D) cells (decode l w)

theorem total_eq {s : ReductionAdjoint.Layout n} {m : ℕ} (l : Layout P s m)
    (w : Tensor P) (reps : Finset (ℤ × ℤ)) (D : CellLayerData (count s) C nE nM)
    (cells : D.mesh.count = n) (j : Fin (count s)) :
    (decodedData l w reps D cells).cert.adjointDefect j = AdjointDefectScalars.cap l.defect w j .total := rfl

end
end AlpogeBuckmaster.Translation.ReductionEntriesPacked
