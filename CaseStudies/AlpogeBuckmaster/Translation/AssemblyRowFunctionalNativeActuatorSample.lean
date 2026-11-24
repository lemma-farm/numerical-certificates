import Translation.AssemblyRowFunctionalNativeActuatorResidual
import Translation.PairSurrogateSampler
import Translation.AssemblyRowFunctionalNativeActuators

namespace AlpogeBuckmaster.Translation.AssemblyRows.NativeProgram
open Breakdown Breakdown.CertCell Assembly Breakdown.CellCert.CellAnalysis
open NumericalCertificates RealNode ComplexNode CellPolynomials TensorMap
open PairSurrogate (Sampler actuatorModeMap samplerOfActuatorSupport)
open Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation FourierReference
noncomputable section

variable {D : CellLayerData k C e m} {R : CellCalculus.CellCalculusEntry D}

def actualSample (layout : ActuatorSupport.Layout P n k) (walls : TensorMap [P] [Vec 4])
    (m : ℕ) (i : Fin k) (label : ℤ × ℤ) : TensorMap (P :: Tests) [CVec 3] :=
  (exactArgs (layout.field i) walls).pipeMaps
    (actuatorModeMap (layout.chart i) ((layout.members i).map ProfileField.CompactMember.rep)
      (labelHarmonic m label))

def actuatorSampleDifference (layout : ActuatorSupport.Layout P n k)
    (approximants : ActuatorModelLayout P n k) (walls : TensorMap [P] [Vec 4])
    (m : ℕ) (K : Fin n) (i : Fin k) (label : ℤ × ℤ) : TensorMap (P :: Tests) [CVec 3] :=
  difference (actualSample layout walls m i label)
    (modelSample (approximants.layouts i) (approximants.coefficients i) walls K .velocity label)

theorem actuatorSampleDifference_at (layout : ActuatorSupport.Layout P n k)
    (approximants : ActuatorModelLayout P n k) (walls : TensorMap [P] [Vec 4])
    (sample : Sampler D) (K : Fin D.mesh.count) (K' : Fin n) (i : Fin k) (label : ℤ × ℤ)
    (w : Tensor P) (u v σ θ ε : ℝ) (j : Fin 3)
    (box : CellLeafQuery.decodeBox walls w = D.mesh.box K)
    (trueField : vectorAt (actualSample layout walls D.azimuthOrder i label)
        (.cons w (inputs u v σ θ ε)) j =
        ((sample.velocity i label).eval (FourierReference.velocityInputs (sample.data i) 0
          (planePoint (CellLeafQuery.point (D.mesh.box K) u v)))).get .here (vecCoord j))
    (approx : (D.actuatorValues i).labels K = InstanceModel.labels (approximants.layouts i) K' .velocity)
    (coeff : (D.actuatorValues i).comp K label j =
      InstanceModel.polynomial (approximants.layouts i) (approximants.data w i) K' .velocity label j.val) :
    vectorAt (actuatorSampleDifference layout approximants walls D.azimuthOrder K' i label)
      (.cons w (inputs u v σ θ ε)) j =
      rowActuatorDifference sample K label i (CellLeafQuery.point (D.mesh.box K) u v) j := by
  let model : TensorMap (P :: Tests) [CVec 3] :=
    modelSample (approximants.layouts i) (approximants.coefficients i) walls K' .velocity label
  change vectorAt (difference (actualSample layout walls D.azimuthOrder i label) model)
    (.cons w (inputs u v σ θ ε)) j = _
  have mv : vectorAt model (.cons w (inputs u v σ θ ε)) j =
      (InstanceModel.polynomial (approximants.layouts i) (approximants.data w i)
        K' .velocity label j.val).eval (CellLeafQuery.decodeBox walls w)
          (CellLeafQuery.point (CellLeafQuery.decodeBox walls w) u v) :=
    modelSample_at (approximants.layouts i) (approximants.coefficients i) walls K' .velocity label w u v σ θ ε j
  rw [difference_at,trueField,rowActuatorDifference,mv,box]
  unfold actuatorModelPoly
  rw [approx]
  split_ifs with h
  · rw [coeff]
  · rw [InstanceModel.polynomial_off_labels _ _ _ _ _ h _]

theorem actualSample_at (layout : ActuatorSupport.Layout P n k) (walls : TensorMap [P] [Vec 4])
    (w : Tensor P) (i : Fin k) (label : ℤ × ℤ) (m : ℕ) (u v σ θ ε : ℝ) (j : Fin 3) :
    let p := CellLeafQuery.point (CellLeafQuery.decodeBox walls w) u v
    vectorAt (actualSample layout walls m i label) (.cons w (inputs u v σ θ ε)) j =
      ((actuatorModeMap (layout.chart i) ((layout.members i).map ProfileField.CompactMember.rep)
        (labelHarmonic m label)).eval (FourierReference.velocityInputs (read (layout.field i) w)
          0 (planePoint p))).get .here (vecCoord j) := by
  intro p
  simp only [vectorAt, actualSample, pipeMaps_eval, exactArgs_eval]
  rfl

/-- The actual modal program reads the same compact actuator as the canonical
support sampler. Transport to a cell with the same actuator keeps the evaluator. -/
theorem actualSample_of_support_at (layout : ActuatorSupport.Layout P n k)
    (w : (ActuatorSupport.certificate layout).witness) (D Q : CellLayerData k C e m)
    (F : GivenShapeEntry k)
    (modes : ∀ i, VelocityFormula ((ActuatorSupport.shapeEntry layout w.val F).actuatorParams i)
      ((ActuatorSupport.shapeEntry layout w.val F).actuators i))
    (neg : ∀ i, ConjugateKeys ((ActuatorSupport.shapeEntry layout w.val F).actuatorParams i)
      ((ActuatorSupport.shapeEntry layout w.val F).actuators i))
    (flip : ∀ i, FlipKeys ((ActuatorSupport.shapeEntry layout w.val F).actuatorParams i)
      ((ActuatorSupport.shapeEntry layout w.val F).actuators i))
    (order : Q.azimuthOrder = D.azimuthOrder)
    (field : ∀ i, Q.cert.actuator i = (ActuatorSupport.withActuators layout w.val D F).cert.actuator i)
    (walls : TensorMap [P] [Vec 4]) (i : Fin k) (label : ℤ × ℤ) (u v σ θ ε : ℝ) (j : Fin 3) :
    let p := CellLeafQuery.point (CellLeafQuery.decodeBox walls w.val) u v
    let sample : Sampler Q := (samplerOfActuatorSupport layout w D F modes neg flip).ofPhysicalEq order field
    vectorAt (actualSample layout walls Q.azimuthOrder i label) (.cons w.val (inputs u v σ θ ε)) j =
      ((sample.velocity i label).eval (FourierReference.velocityInputs (sample.data i) 0
        (planePoint p))).get .here (vecCoord j) := by
  intro p sample
  rw [actualSample_at, order]
  rfl

theorem actuatorModelLabels (layout : ActuatorModelLayout P n k) (w : Tensor P)
    (D : CellLayerData k C e m) (count : D.mesh.count = n) (K : Fin D.mesh.count) (i : Fin k) :
    ((layout.withActuatorValues w D count).actuatorValues i).labels K =
      InstanceModel.labels (layout.layouts i) (K.cast count) .velocity := by
  subst n
  rfl

theorem actuatorModelCoefficient (layout : ActuatorModelLayout P n k) (w : Tensor P)
    (D : CellLayerData k C e m) (count : D.mesh.count = n) (K : Fin D.mesh.count) (i : Fin k)
    (ι : ℤ × ℤ) (j : Fin 3) :
    ((layout.withActuatorValues w D count).actuatorValues i).comp K ι j =
      InstanceModel.polynomial (layout.layouts i) (layout.data w i) (K.cast count) .velocity ι j.val := by
  subst n
  rfl

/-- Replay the active-row certificate at any point of the same physical cell. -/
theorem point_of_projection {A : AssemblyEntry D R} {sample : Sampler D}
    {E : RowEnvelopeViews A degree P} (K : Fin D.mesh.count) (label : (A.blocks K).actuatorRows)
    (i : Fin k) (walls : TensorMap [P] [Vec 4]) (diff : TensorMap (P :: Tests) [CVec 3])
    (regions : List (Region P Tests)) (w : (certificate regions).witness)
    (box : CellLeafQuery.decodeBox walls w.val = D.mesh.box K)
    (sampleAt : ∀ u v ε j, vectorAt diff (.cons w.val (inputs u v 0 0 ε)) j =
      rowActuatorDifference sample K label.1 i (CellLeafQuery.point (D.mesh.box K) u v) j)
    (pass : pointCheck diff walls (E K label i) ∈ regions) :
    ∀ p ∈ (D.mesh.box K).rect, ∀ ε > 0, allPositive [[]] ((WeightEnclosure.amplitudeRows 3).eval
      (WeightEnclosure.amplitudeArguments (rowActuatorDifference sample K label.1 i p)
        ‖(rowEnvelopePoly E w.val K label i).eval (D.mesh.box K) p‖ ε)) := by
  intro p hp ε hε
  obtain ⟨u,v,hp⟩ := CellLeafQuery.exists_point (D.mesh.box K) hp
  have hc := (pointCheck_mem diff walls (E K label i) w.val u v 0 0 ε).1
    (project regions w _ pass u v 0 0 ε hε)
  have vec : vectorAt diff (.cons w.val (inputs u v 0 0 ε)) =
      rowActuatorDifference sample K label.1 i p := funext fun j => (sampleAt u v ε j).trans
        (congrArg (fun t => rowActuatorDifference sample K label.1 i t j) hp)
  have poly : decodeCellPoly degree (read (E K label i) w.val) = rowEnvelopePoly E w.val K label i := rfl
  rwa [box,hp,vec,poly] at hc

/-- Off-row equality is tested entry by entry, including the complex phase. -/
theorem off_of_projection {sample : Sampler D} (K : Fin D.mesh.count) (label : ℤ × ℤ) (i : Fin k)
    (diff : TensorMap (P :: Tests) [CVec 3])
    (regions : List (Region P Tests)) (w : (certificate regions).witness)
    (sampleAt : ∀ u v ε j, vectorAt diff (.cons w.val (inputs u v 0 0 ε)) j =
      rowActuatorDifference sample K label i (CellLeafQuery.point (D.mesh.box K) u v) j)
    (pass : offCheck diff ∈ regions) :
    ∀ p ∈ (D.mesh.box K).rect, TreeGauge.EntriesVanish
      (fun o : Coord [1,3] => rowActuatorDifference sample K label i p (o 1)) := by
  intro p hp ε hε o
  obtain ⟨u,v,hp⟩ := CellLeafQuery.exists_point (D.mesh.box K) hp
  have hc := (offCheck_mem diff w.val u v 0 0 ε).1 (project regions w _ pass u v 0 0 ε hε)
  have vec : vectorAt diff (.cons w.val (inputs u v 0 0 ε)) =
      rowActuatorDifference sample K label i p := funext fun j => (sampleAt u v ε j).trans
        (congrArg (fun t => rowActuatorDifference sample K label i t j) hp)
  rw [vec] at hc
  let env : Tuple Tensor [CMat 1 3,R0] := .cons
    (fun o => rowActuatorDifference sample K label i p (o 1)) (.cons (fun _ => ε) .nil)
  change allPositive [[1,3]] ((TreeGauge.zeroEntries 1 3).eval env) at hc
  change 0 < ((TreeGauge.zeroEntries 1 3).eval env).get .here o
  cases ht : (TreeGauge.zeroEntries 1 3).eval env with
  | cons a rest => rw [ht] at hc; exact hc.1 o

end
end AlpogeBuckmaster.Translation.AssemblyRows.NativeProgram
