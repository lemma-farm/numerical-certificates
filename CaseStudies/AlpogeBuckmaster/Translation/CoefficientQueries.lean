import Certificate.CoefficientQueries
import Auxiliary.FarFieldValues
import Translation.WeightEnclosureReductionSamples

namespace AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell
open Breakdown.CellLayerSystem InstanceData
open TensorMap (pairMaps_eval pipeMaps_eval)
noncomputable section

def coefficientEnv (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s))
    (seed : Tensor (Vec (Parameters s))) (ε : ℝ) (p : ℝ × ℝ) : Tuple Tensor (CoefficientArgs s) :=
  .cons w (.cons seed (.cons (fun _ => ε) (.cons (fun _ => p.1) (.cons (fun _ => p.2) .nil))))

theorem coefficientQuery_eval (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s))
    (seed : Tensor (Vec (Parameters s))) (ε : ℝ) (p : ℝ × ℝ) (ι : Label) :
    (coefficientQuery s ι).eval (coefficientEnv s w seed ε p) =
      query s w seed ε 0 (planePoint p) 0 ι := by
  unfold coefficientQuery
  simp only [pairMaps_eval, pipeMaps_eval]
  let tag : Tensor (Flags 2) := fun o =>
    (if ((o 0).val : ℤ) - 0 = 0 then 1 else 0)*ι.1 +
    (if ((o 0).val : ℤ) - 1 = 0 then 1 else 0)*ι.2
  change (Tuple.cons (F := Tensor) (a := Reduction.Data s) w
    (.cons (a := R0) (fun _ => ε) (.cons (a := Vec (Parameters s)) seed
      (.cons (a := R0) (fun _ => 0)
        (((FarField.planePointMap (Reduction.Data s)).eval (FarField.planeInput w p)).append
          (.cons (a := Vec 3) (fun _ => 0) (.cons (a := Flags 2) tag .nil))))))) = _
  rw [FarField.planePointMap_eval]
  have tag_eq : tag = fun o => if (o 0).val = 0 then ι.1 else ι.2 := by
    funext o
    have bound : (o 0).val < 2 := (o 0).isLt
    have values : (o 0).val = 0 ∨ (o 0).val = 1 := by omega
    rcases values with h|h <;> norm_num [tag,h]
  rw [tag_eq]
  rfl

theorem coefficientWeightPoint_eval (s : Reduction.Layout n width c e m)
    (w : Tensor (Reduction.Data s)) (seed : Tensor (Vec (Parameters s))) (ε : ℝ) (p : ℝ × ℝ) :
    (coefficientWeightPoint s).eval (coefficientEnv s w seed ε p) =
      .cons (Reduction.weightData s w) (.cons (vector (planePoint p)) .nil) := by
  rw [coefficientWeightPoint, pipeMaps_eval, coefficientQuery_eval]
  simp only [weightPoint, pairMaps_eval, pipeMaps_eval]
  change ((weightInput s).eval (.cons w .nil)).append
    (.cons (a := Vec 3) (vector (planePoint p)) .nil : Tuple Tensor [Vec 3]) = _
  rw [weightInput_eval]
  rfl

theorem coefficientPeriod_eval (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s))
    (reps : Finset Label) (D : CellLayerData (Parameters s) (Fin c) e m)
    (count : D.mesh.count = n) (B : ReductionEntries (Parameters s))
    (seed : Tensor (Vec (Parameters s))) (ε : ℝ) (p : ℝ × ℝ) :
    let q := enclosureParameter (shiftLayout s) (shiftData s w) seed
    (coefficientPeriod s).eval (coefficientEnv s w seed ε p) =
      .cons (fun _ => (Reduction.decodedData s w reps D count B).cert.period q) .nil := by
  intro q
  rw [coefficientPeriod, pipeMaps_eval, coefficientQuery_eval, periodQuery_eval,
    period_from_shape s w reps D count B]

theorem coefficientEpsFrame_eval (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s))
    (i : Fin e) (seed : Tensor (Vec (Parameters s))) (ε : ℝ) (p : ℝ × ℝ) :
    let q := enclosureParameter (shiftLayout s) (shiftData s w) seed
    (coefficientEpsFrame s i).eval (coefficientEnv s w seed ε p) =
      .cons (fun _ => (Reduction.paperInstance s w).epsFrame q i) .nil := by
  intro q
  rw [coefficientEpsFrame, pipeMaps_eval, coefficientQuery_eval, frameQuery_eval]
  rfl

theorem coefficientMuFrame_eval (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s))
    (i : Fin m) (seed : Tensor (Vec (Parameters s))) (ε : ℝ) (p : ℝ × ℝ) :
    let q := enclosureParameter (shiftLayout s) (shiftData s w) seed
    (coefficientMuFrame s i).eval (coefficientEnv s w seed ε p) =
      .cons (fun _ => (Reduction.paperInstance s w).muFrame q i) .nil := by
  intro q
  rw [coefficientMuFrame, pipeMaps_eval, coefficientQuery_eval, frameQuery_eval]
  rfl

theorem coefficientWeight_eval (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s))
    (reps : Finset Label) (D : CellLayerData (Parameters s) (Fin c) e m)
    (count : D.mesh.count = n) (B : ReductionEntries (Parameters s))
    (seed : Tensor (Vec (Parameters s))) (ε : ℝ) (p : ℝ × ℝ) :
    (coefficientWeight s).eval (coefficientEnv s w seed ε p) =
      .cons (fun _ => (Reduction.decodedData s w reps D count B).cert.weightFn (planePoint p)) .nil := by
  rw [coefficientWeight, pipeMaps_eval, coefficientQuery_eval, scalarQuery_eval]
  have same := ShapeCandidate.shift_eq (Reduction.rowLayout s)
    (ReductionScalars.baseShape s.base (Reduction.root s w))
  change Tuple.cons (F := Tensor) (a := R0)
    (fun _ => ShiftEnclosure.packedEntry (shiftData s w) 0 ScalarField.weight.column) .nil =
      .cons (fun _ => ShiftEnclosure.packedEntry
        (ShapeValues.shiftData (shiftLayout s) (shapeData s w)) 0 ScalarField.weight.column) .nil
  rw [same]

end
end AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
