import Certificate.InstanceDataComplete
import Translation.InstanceDataCoupled
import Translation.WeightEnclosureShape

namespace AlpogeBuckmaster.Translation.InstanceData
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell WeightEnclosure
open RowActuators (Layout)
open private baseArgs_eval pull_mem one from Translation.AppendBlock
open private pull from Certificate.AppendBlock
open private liftSlack_mem from Translation.WeightEnclosureShape
noncomputable section

attribute [local irreducible] Region.Mem

variable (s : Layout n) (t : WeightTableLayout width c s.rowShift.shift.chart.parameters nE nM)
  (forms : ShapeLayout t.weights) (m : ModeLayout s.rowShift.shift.chart.parameters nE nM)
  (pins : InstanceDataPins.Layout (ShapeCandidate.Data s) s.rowShift.shift.chart.parameters n)

set_option maxHeartbeats 450000 in
def fullCoupledWitness (w : (fullCertificate s t forms m pins).witness) :
    (coupledCertificate s t m pins).witness :=
  ⟨w.val,fun xs h => by
    have pass := w.property xs h
    simp only [fullCertificate,Region.inter_mem] at pass
    exact pass.1⟩

private def shapeTests (s : Layout n) (ε u v : Tensor R0) : Tuple Tensor (ShapeCandidate.Tests s) :=
  .cons ε (.cons u (.cons v (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0)
    (.cons (fun _ => 0) (.cons (fun _ => 0) .nil)))))))

private theorem weightShapeArgs_eval (w : Tensor (CoupledData s width)) (ε u v : Tensor R0) :
    (weightShapeArgs s width).eval (.cons w (shapeTests s ε u v)) =
      .cons (coupledWeights s w) (.cons ε (.cons u (.cons v .nil))) := by
  rw [weightShapeArgs,TensorMap.pairMaps_eval,TensorMap.pipeMaps_eval]
  change ((weightInput s width).eval (.cons w .nil)).append
    (.cons ε (.cons u (.cons v .nil)) : Tuple Tensor [R0,R0,R0]) = _
  rw [one ((weightInput s width).eval (.cons w .nil))]
  rfl

set_option maxHeartbeats 500000 in
def fullShapeWitness (w : (fullCertificate s t forms m pins).witness) :
    (fullWeightCertificate t.weights forms).witness := by
  refine ⟨coupledWeights s w.val,?_⟩
  intro xs hp
  cases xs with | cons ε tail =>
  cases tail with | cons u tail =>
  cases tail with | cons v tail =>
  cases tail
  let args := shapeTests s ε u v
  have hε : ∀ j, 0 < ε j := by
    have base := (liftSlack_mem (WeightEnclosure.certificate t.weights).premise
      (coupledWeights s w.val) ε u v).1 hp
    unfold Region.Mem at base
    exact base.1
  have pre₀ : (InstanceData.certificate s m).premise.Mem (coupledCell s w.val) args := by
    change (CellConstants.certificate s).premise.Mem _ _
    unfold CellConstants.certificate ShapeCandidate.certificate Region.Mem
    change (∀ j, 0 < ε j) ∧ True
    exact ⟨hε,trivial⟩
  have pre : (fullCertificate s t forms m pins).premise.Mem w.val args :=
    (pull_mem _ _ _ _ _ _
      (baseArgs_eval (a := (ShapeCandidate.Data s).shape.head!) (b := width) w.val args)).mpr pre₀
  have h := w.property args pre
  simp only [fullCertificate,Region.inter_mem] at h
  exact (pull_mem _ (fullWeightCertificate t.weights forms).conclusion _ _ _ _
    (weightShapeArgs_eval s w.val ε u v)).mp h.2

set_option maxHeartbeats 450000 in
/-- A single packed witness provides the full instance of the paper on
the same given-field decoder, with explicit pin, chart and mode data. -/
theorem instance_of_full_witness (jmax : ℕ)
    (w : (fullCertificate s t forms (coupledModes s t jmax) pins).witness)
    (D : CellLayerData s.rowShift.shift.chart.parameters (Fin c) nE nM) (count : D.mesh.count = n)
    (reps : Finset (ℤ × ℤ)) :
    let x := coupledInstance s t jmax w.val
    let cell := coupledCell s w.val
    let A := instanceAmbient s cell D count pins x
    let d := GivenCandidate.decodedData s cell reps A rfl
    let X := GivenCandidate.instanceData s cell x
    Instance.IsInstanceEntry d X ∧ Bridge.IsModeClass d.cert.symmetries d.azimuthOrder := by
  exact instance_of_coupled_witness s t jmax pins
    (fullCoupledWitness s t forms (coupledModes s t jmax) pins w) D count reps
    (WeightEnclosure.isWeightValues t.weights forms
      (fullShapeWitness s t forms (coupledModes s t jmax) pins w))

end
end AlpogeBuckmaster.Translation.InstanceData
