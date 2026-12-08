import Certificate.OffsetEnclosureFields
import Translation.OffsetEnclosurePacked

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates RealNode Breakdown Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open InstantiationCandidate (Layout)
open ProfileField
open ShiftEnclosure (vectorTensor)
open PotentialEntry (read read_pipe)
open private dataMap from Certificate.AppendBlock
open private dataMap_eval from Auxiliary.OffsetEnclosureCandidate
open private one from Translation.AppendBlock
noncomputable section

def fieldInput (s : Layout n) (w : Tensor (ReductionCandidate.Data s))
    (q : Fin (count s) → ℝ) (t : ℝ) (y : Space) : Tuple Tensor (FieldInputs s) :=
  .cons w (.cons (fun u => q (u 0)) (.cons (scalar t) (.cons (vectorTensor y) .nil)))

def familyData (s : Layout n) (w : Tensor (ReductionCandidate.Data s)) : Tensor (Family s) :=
  ShiftEnclosure.familyData (shiftLayout s) (InstantiationCandidate.shiftTable s (ReductionCandidate.core s w))

theorem familyInput_read (s : Layout n) (w : Tensor (ReductionCandidate.Data s)) :
    read (familyInput s) w = familyData s w := by
  simp only [familyInput, read_pipe, shiftInput_read]
  rfl

theorem pressureBlock_read (s : Layout n) (w : Tensor (ReductionCandidate.Data s)) :
    read (pressureBlock s) w = InstantiationCandidate.pressureData s (ReductionCandidate.core s w) := by
  simp only [pressureBlock, instantiationInput]
  rfl

theorem velocityInputs_eval (s : Layout n) (w : Tensor (ReductionCandidate.Data s))
    (q : Fin (count s) → ℝ) (t : ℝ) (y : Space) :
    (velocityInputs s).eval (fieldInput s w q t y) =
      .cons (familyData s w) (.cons (fun u => q (u 0)) (.cons (scalar t) (.cons (vectorTensor y) .nil))) := by
  unfold velocityInputs
  erw [TensorMap.pairMaps_eval]
  have hFamily : (familyInput s).eval (.cons w .nil) = .cons (familyData s w) .nil :=
    (one _).trans (congrArg (fun v => Tuple.cons v .nil) (familyInput_read s w))
  rw [show (dataMap (familyInput s) (Query s)).eval (fieldInput s w q t y) =
    (familyInput s).eval (.cons w .nil) from dataMap_eval _ _ _, hFamily]
  rfl

theorem pressureInputs_eval (s : Layout n) (w : Tensor (ReductionCandidate.Data s))
    (q : Fin (count s) → ℝ) (t : ℝ) (y : Space) :
    (pressureInputs s).eval (fieldInput s w q t y) =
      .cons (InstantiationCandidate.shiftTable s (ReductionCandidate.core s w))
        (.cons (InstantiationCandidate.pressureData s (ReductionCandidate.core s w))
          (.cons (fun u => q (u 0)) (.cons (scalar t) (.cons (vectorTensor y) .nil)))) := by
  unfold pressureInputs
  erw [TensorMap.pairMaps_eval, TensorMap.pairMaps_eval]
  have hShift : (shiftInput s).eval (.cons w .nil) =
      .cons (InstantiationCandidate.shiftTable s (ReductionCandidate.core s w)) .nil :=
    (one _).trans (congrArg (fun v => Tuple.cons v .nil) (shiftInput_read s w))
  have hPressure : (pressureBlock s).eval (.cons w .nil) =
      .cons (InstantiationCandidate.pressureData s (ReductionCandidate.core s w)) .nil :=
    (one _).trans (congrArg (fun v => Tuple.cons v .nil) (pressureBlock_read s w))
  rw [show (dataMap (shiftInput s) (Query s)).eval (fieldInput s w q t y) =
    (shiftInput s).eval (.cons w .nil) from dataMap_eval _ _ _, hShift,
    show (dataMap (pressureBlock s) (Query s)).eval (fieldInput s w q t y) =
    (pressureBlock s).eval (.cons w .nil) from dataMap_eval _ _ _, hPressure]
  rfl

theorem pressureJet_eval (s : Layout n) (w : Tensor (ReductionCandidate.Data s))
    (q : Fin (count s) → ℝ) (t : ℝ) (y : Space) :
    (pressureJet s).eval (fieldInput s w q t y) =
      (PressureShape.evaluateShiftPressure (shiftLayout s) s.pressure).eval
        (.cons (InstantiationCandidate.shiftTable s (ReductionCandidate.core s w))
          (.cons (InstantiationCandidate.pressureData s (ReductionCandidate.core s w))
          (.cons (fun u => q (u 0)) (.cons (scalar t) (.cons (vectorTensor y) .nil))))) := by
  unfold pressureJet
  exact (TensorMap.pipeMaps_eval _ _ _).trans (congrArg _ (pressureInputs_eval s w q t y))

private def shiftWitness (s : Layout n) (m : ℕ) (w : (candidate s m).witness) :
    (ShiftEnclosure.certificate (shiftLayout s)).witness :=
  let b := OffsetEnclosure.baseWitness s m w
  let ref := AppendBlock.baseWitness (ReferenceInstantiation.certificate s) (AdjointLinks.coefficientBlock (count s)) b
  let inst := ReferenceInstantiation.baseWitness s ref
  let adj := InstantiationCandidate.baseWitness s inst
  let con := AdjointCandidate.constantsWitness s.base adj
  let shape := CellConstants.shapeWitness s.base.base con
  let row := ShapeCandidate.baseWitness s.base.base shape
  RowShift.shiftWitness s.base.base.rowShift (RowActuators.rowShiftWitness s.base.base row)

def velocityWitness (s : Layout n) (m : ℕ) (w : (candidate s m).witness) :
    (affineCertificate (shiftLayout s).chart (shiftLayout s).centre (shiftLayout s).tangents
      (shiftLayout s).arity).witness :=
  ShiftEnclosure.familyWitness (shiftLayout s) (shiftWitness s m w)

set_option maxRecDepth 3000 in
theorem velocityWitness_data (s : Layout n) (m : ℕ) (w : (candidate s m).witness) :
    (velocityWitness s m w).val = familyData s (baseData s m w.val) := rfl


end
end AlpogeBuckmaster.Translation.OffsetEnclosure
