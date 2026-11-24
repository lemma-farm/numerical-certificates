import Translation.AdjointDefectCentreSources
import Translation.AdjointDefectCentreTransport
import Translation.AdjointDefectCentreCoordinates
import Certificate.AdjointDefectCentreSample
import Translation.LinkedPotentials
import Translation.OffsetEnclosureProgramInputs

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode DefectFields ProfileField

noncomputable section

private abbrev Q (s : LinkedPotentials.Layout n) :=
  CentreQuery (LinkedPotentials.Data s) (LinkedPotentials.parameters s)

private def dataView {k : ℕ} (v : TensorMap [P] [A]) : TensorMap (CentreQuery P k) (CentreQuery A k) :=
  let data : TensorMap (CentreQuery P k) [P] := tensorMap [w,_q,_σ,_y] => yieldTensors [w]
  let query : TensorMap (CentreQuery P k) [Vec k,R0,Vec 3] := tensorMap [_w,q,σ,y] => yieldTensors [q,σ,y]
  (data.pipeMaps v).pairMaps query

private def linkedBase (s : LinkedPotentials.Layout n) :
    TensorMap [LinkedPotentials.Data s] [ReductionCandidate.Data s.base] :=
  AppendBlock.prefixMap (LinkedPotentials.width s) s.extraWidth

private def adjointView (s : LinkedPotentials.Layout n) :
    TensorMap [AdjointCandidate.Data s.base.base] [AdjointShape.Data (OffsetEnclosure.adjointLayout s.base)] :=
  tensorMap [w] =>
    letTensor field : AdjointShape.Data (OffsetEnclosure.adjointLayout s.base) :=
      AdjointCandidate.adjointView s.base.base w;
    yieldTensors [field]

private def linkedAdjoint (s : LinkedPotentials.Layout n) :
    TensorMap [LinkedPotentials.Data s] [AdjointShape.Data (OffsetEnclosure.adjointLayout s.base)] :=
  ((linkedBase s).pipeMaps (OffsetEnclosure.adjointInput s.base)).pipeMaps (adjointView s)

private def linkedFrequency (s : LinkedPotentials.Layout n) : TensorMap (Q s) [R0] :=
  (dataView (linkedBase s)).pipeMaps (OffsetEnclosure.frequencyRow s.base 0)

private def linkedWeight (s : LinkedPotentials.Layout n) : TensorMap (Q s) [R0] :=
  let shift := (linkedBase s).pipeMaps (OffsetEnclosure.shiftInput s.base)
  (dataView shift).pipeMaps (tensorMap [w,_q,_σ,_y] =>
    letTensor weight : R0 := ShiftEnclosure.readAt w ScalarField.weight.column;
    yieldTensors [weight])

private def linkedPinCoefficient (s : LinkedPotentials.Layout n) (j l : Fin (LinkedPotentials.parameters s)) :
    TensorMap (Q s) [R0] :=
  let b := s.base
  let k := LinkedPotentials.parameters s
  let links := (linkedBase s).pipeMaps (AppendBlock.suffixMap (ReductionCandidate.width b)
    (ReductionCandidate.linksWidth b))
  (dataView links).pipeMaps (tensorMap [w,_q,_σ,_y] =>
    letTensor coef : R0 := ShiftEnclosure.readAt w (k+k*k+(j.val*k+l.val));
    yieldTensors [coef])

private def linkedTransport (s : LinkedPotentials.Layout n) (j : Fin (LinkedPotentials.parameters s)) :
    TensorMap (Q s) [V3] :=
  let c := OffsetEnclosure.shiftLayout s.base
  let family := dataView ((linkedBase s).pipeMaps (OffsetEnclosure.familyInput s.base))
  let a := OffsetEnclosure.adjointLayout s.base
  let adj := dataView (linkedAdjoint s)
  centreTransportSample (linkedFrequency s) (adj.pipeMaps (adjointValue a j))
    (adj.pipeMaps ((adjointTimeArgs a j).pipeMaps (ProfileTime.evaluate a.chart (a.members j))))
    (adj.pipeMaps (adjointJacobian a j))
    (family.pipeMaps (movedCentreValue c.chart c.centre c.tangents))
    (family.pipeMaps (movedCentreJacobian c.chart c.centre c.tangents))

/-- The centre secants on the installed reduction candidate use its shared
profile and adjoint blocks, exact link coefficients, and active potential row. -/
def linkedCentreSecant (s : LinkedPotentials.Layout n) (j : Fin (LinkedPotentials.parameters s)) :
    TensorMap (ParameterSecantQuery (LinkedPotentials.Data s) (LinkedPotentials.parameters s)) [V3] :=
  let p := LinkedPotentials.potentialLayout s
  let adj := (dataView (linkedAdjoint s)).pipeMaps (adjointHessian (OffsetEnclosure.adjointLayout s.base) j)
  centreRemainderSecant p j (linkedWeight s) (linkedTransport s j) (adj.pipeMaps laplacian)
    (pinDivergence (linkedPinCoefficient s j) (generatorHessian p))


open Breakdown Breakdown.AdjointDefect Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation Breakdown.CellLayerSystem FourierReference MeasureTheory
open ShiftEnclosure (packedEntry vectorTensor)
open PotentialEntry (read read_pipe)
open private one from Translation.AppendBlock
open private shared_shape from Auxiliary.AdjointEnclosureField
open scoped ContDiff Topology

set_option maxHeartbeats 1900000

private theorem dataView_eval {k : ℕ} (v : TensorMap [P] [A]) (w : Tensor P)
    (q : Fin k → ℝ) (σ : ℝ) (y : Space) :
    (dataView v).eval (sampleArgs w q σ y) = sampleArgs (read v w) q σ y := by
  unfold dataView
  rw [TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change ((v.eval (.cons w .nil)).append _ : Tuple Tensor (CentreQuery A k)) = _
  rw [one (v.eval (.cons w .nil))]
  rfl

private theorem dataView_sample_eval {k : ℕ} (v : TensorMap [P] [A])
    (f : TensorMap (CentreQuery A k) ts) (w : Tensor P)
    (q : Fin k → ℝ) (σ : ℝ) (y : Space) :
    ((dataView v).pipeMaps f).eval (sampleArgs w q σ y) = f.eval (sampleArgs (read v w) q σ y) :=
  (TensorMap.pipeMaps_eval _ _ _).trans (congrArg f.eval (dataView_eval v w q σ y))

private theorem linkedBase_read (s : LinkedPotentials.Layout n) (w : Tensor (LinkedPotentials.Data s)) :
    read (linkedBase s) w = LinkedPotentials.baseData s w := rfl

private theorem linkedAdjoint_read (s : LinkedPotentials.Layout n) (w : Tensor (LinkedPotentials.Data s)) :
    read (linkedAdjoint s) w = AdjointCandidate.adjointData s.base.base
      (InstantiationCandidate.baseData s.base (ReductionCandidate.core s.base (LinkedPotentials.baseData s w))) := by
  calc
    _ = read (adjointView s) (read ((linkedBase s).pipeMaps (OffsetEnclosure.adjointInput s.base)) w) :=
      read_pipe _ (adjointView s) w
    _ = read (adjointView s) (OffsetEnclosure.adjointPrefix s.base (LinkedPotentials.baseData s w)) :=
      congrArg (read (adjointView s)) (read_pipe (linkedBase s) (OffsetEnclosure.adjointInput s.base) w)
    _ = _ := by rw [OffsetEnclosure.adjointPrefix_eq]; rfl

private theorem linkedFamily_read (s : LinkedPotentials.Layout n) (w : Tensor (LinkedPotentials.Data s)) :
    read ((linkedBase s).pipeMaps (OffsetEnclosure.familyInput s.base)) w =
      OffsetEnclosure.familyData s.base (LinkedPotentials.baseData s w) := by
  calc
    _ = read (OffsetEnclosure.familyInput s.base) (LinkedPotentials.baseData s w) :=
      read_pipe (linkedBase s) (OffsetEnclosure.familyInput s.base) w
    _ = _ := OffsetEnclosure.familyInput_read s.base _

private theorem linkedWeight_eval (s : LinkedPotentials.Layout n) (w : Tensor (LinkedPotentials.Data s))
    (q : Fin (LinkedPotentials.parameters s) → ℝ) (σ : ℝ) (y : Space) :
    (linkedWeight s).eval (sampleArgs w q σ y) =
      .cons (fun _ => packedEntry (InstantiationCandidate.shiftTable s.base
        (ReductionCandidate.core s.base (LinkedPotentials.baseData s w))) 0 ScalarField.weight.column) .nil := by
  unfold linkedWeight
  erw [TensorMap.pipeMaps_eval, dataView_eval]
  have source : read ((linkedBase s).pipeMaps (OffsetEnclosure.shiftInput s.base)) w =
      InstantiationCandidate.shiftTable s.base (ReductionCandidate.core s.base (LinkedPotentials.baseData s w)) :=
    (read_pipe (linkedBase s) (OffsetEnclosure.shiftInput s.base) w).trans
      (OffsetEnclosure.shiftInput_read s.base _)
  rw [source]
  let x := sampleArgs (InstantiationCandidate.shiftTable s.base
    (ReductionCandidate.core s.base (LinkedPotentials.baseData s w))) q σ y
  change Tuple.cons ((ShiftEnclosure.readAt .here ScalarField.weight.column).eval x) .nil = _
  congr 1
  funext o
  exact ShiftEnclosure.readAt_eval .here _ x o

private theorem linkedPinCoefficient_eval (s : LinkedPotentials.Layout n) (w : Tensor (LinkedPotentials.Data s))
    (j l : Fin (LinkedPotentials.parameters s)) (q : Fin (LinkedPotentials.parameters s) → ℝ) (σ : ℝ) (y : Space) :
    (linkedPinCoefficient s j l).eval (sampleArgs w q σ y) =
      .cons (fun _ => AdjointLinks.pinCoef (ReductionCandidate.links s.base (LinkedPotentials.baseData s w)) j l) .nil := by
  unfold linkedPinCoefficient
  erw [TensorMap.pipeMaps_eval, dataView_eval]
  have source : read ((linkedBase s).pipeMaps (AppendBlock.suffixMap (ReductionCandidate.width s.base)
      (ReductionCandidate.linksWidth s.base))) w = ReductionCandidate.links s.base (LinkedPotentials.baseData s w) :=
    read_pipe (linkedBase s) (AppendBlock.suffixMap _ _) w
  rw [source]
  let x := sampleArgs (ReductionCandidate.links s.base (LinkedPotentials.baseData s w)) q σ y
  let i := LinkedPotentials.parameters s + LinkedPotentials.parameters s * LinkedPotentials.parameters s +
    (j.val * LinkedPotentials.parameters s + l.val)
  change Tuple.cons ((ShiftEnclosure.readAt .here i).eval x) .nil = _
  congr 1
  funext o
  simpa only [AdjointLinks.pinCoef, packedEntry, Nat.zero_add, i, x, sampleArgs, Tuple.get] using
    (ShiftEnclosure.readAt_eval .here i x o)

private theorem linkedFrequency_eval (s : LinkedPotentials.Layout n) (w : Tensor (LinkedPotentials.Data s))
    (B : ReductionEntries (LinkedPotentials.parameters s)) (j : Fin (LinkedPotentials.parameters s))
    (q : Fin (LinkedPotentials.parameters s) → ℝ) (σ : ℝ) (y : Space) :
    (linkedFrequency s).eval (sampleArgs w q σ y) =
      .cons (fun _ => 1 / ((LinkedPotentials.reduction s w B).adjointDefect j).centrePeriod) .nil := by
  simp only [linkedFrequency, TensorMap.pipeMaps_eval, dataView_eval, linkedBase_read]
  rw [show sampleArgs (LinkedPotentials.baseData s w) q σ y =
    OffsetEnclosure.fieldInput s.base (LinkedPotentials.baseData s w) q σ y from rfl,
    OffsetEnclosure.frequencyRow_eq]
  simp [LinkedPotentials.reduction, PotentialEntry.withPotentials, ReductionCandidate.reduction,
    AdjointLinks.defectEntries, AdjointLinks.withAffine, ShapeValues.frequencyCentre]
  rfl


private def linkedAdjointInputWitness (s : LinkedPotentials.Layout n) (w : (LinkedPotentials.certificate s).witness) :
    (AdjointCandidate.certificate s.base.base).witness :=
  let red := LinkedPotentials.baseWitness s w
  let rf := AppendBlock.baseWitness (ReferenceInstantiation.certificate s.base)
    (AdjointLinks.coefficientBlock (LinkedPotentials.parameters s)) red
  let inst := ReferenceInstantiation.baseWitness s.base rf
  InstantiationCandidate.baseWitness s.base inst

private def linkedAdjointWitness (s : LinkedPotentials.Layout n) (w : (LinkedPotentials.certificate s).witness) :
    (AdjointShape.certificate (OffsetEnclosure.adjointLayout s.base)).witness :=
  AdjointCandidate.adjointWitness s.base.base (linkedAdjointInputWitness s w)

private def linkedFamilyWitness (s : LinkedPotentials.Layout n) (w : (LinkedPotentials.certificate s).witness) :
    let t := OffsetEnclosure.shiftLayout s.base
    (affineCertificate t.chart t.centre t.tangents t.arity).witness :=
  let bl := s.base.base.base
  let a := linkedAdjointInputWitness s w
  let base := CellConstants.shapeWitness bl (AdjointCandidate.constantsWitness _ a)
  let rows := ShapeCandidate.baseWitness bl base
  let rs := RowActuators.rowShiftWitness bl rows
  ShiftEnclosure.familyWitness (OffsetEnclosure.shiftLayout s.base) (RowShift.shiftWitness bl.rowShift rs)

private theorem linkedAdjointWitness_eq (s : LinkedPotentials.Layout n) (w : (LinkedPotentials.certificate s).witness) :
    (linkedAdjointWitness s w).val = read (linkedAdjoint s) w.val := by
  rw [linkedAdjoint_read]
  rfl

private theorem linkedFamilyWitness_eq (s : LinkedPotentials.Layout n) (w : (LinkedPotentials.certificate s).witness) :
    (linkedFamilyWitness s w).val = read ((linkedBase s).pipeMaps (OffsetEnclosure.familyInput s.base)) w.val := by
  rw [linkedFamily_read]
  rfl

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
