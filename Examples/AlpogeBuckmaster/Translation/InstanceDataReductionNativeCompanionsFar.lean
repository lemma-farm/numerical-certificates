import Translation.InstanceDataReductionNativeCompanionsFarInputs

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell GivenShape Assembly
open private reference_proj referenceWitness exteriorChecks exteriorWitness
  from Translation.InstanceDataReductionNativeCompanionsFarInputs
open private referenceWalls_eval from Translation.ReferenceFarField
noncomputable section

attribute [local irreducible] Region.Mem Reduction.certificate

private theorem farField_transport {A B : CellLayerData k C e m} {F : FarFieldValueSets}
    (mesh : A.mesh = B.mesh) (order : A.azimuthOrder = B.azimuthOrder)
    (given : A.given = B.given) (hessian : A.givenHess = B.givenHess)
    (charges : A.charges none = B.charges none) (h : FarFieldConditions B F) :
    FarFieldConditions A F where
  chart_valid := h.chart_valid
  strain_enclosed := by simpa only [mesh,given] using h.strain_enclosed
  mean_enclosed := by simpa only [mesh,order,hessian] using h.mean_enclosed
  wave_enclosed := by simpa only [mesh,order,hessian] using h.wave_enclosed
  charges_eq := by simpa only [mesh,charges] using h.charges_eq
  length_common := by simpa only [mesh,charges] using h.length_common
  length_pos := by simpa only [mesh,charges] using h.length_pos
  valueSets_nonneg := by simpa only [mesh] using h.valueSets_nonneg

variable (s : Reduction.Layout n width c e m) (a : Sources s P) (f : FarFieldView s a)
  (w : (withFarFieldChecks s a f).witness)

attribute [local irreducible] FarField.certificate ReferenceInstantiation.certificate

private theorem exterior_projection :
    let A := FarField.onReference s.base.base.base f.reference f.bounds
    IncludedAt (PotentialEntry.read a.exteriorData w.val) (FarField.certificate A).premise
      (FarField.certificate A).conclusion := by
  intro A
  let far := CellReduction.firstWitness a.exteriorData (CellReduction.identityView P)
    (FarField.certificate a.exterior) (f.alignment s a) (exteriorWitness s a f w)
  have pass : IncludedAt (PotentialEntry.read a.exteriorData w.val)
      (FarField.certificate a.exterior).premise (FarField.certificate a.exterior).conclusion := far.property
  exact Eq.mp (congrArg (fun e => IncludedAt (PotentialEntry.read a.exteriorData w.val)
      (FarField.certificate e).premise (FarField.certificate e).conclusion) f.layout_eq) pass

private theorem mesh_of_reference
    (ambient : CellLayerData (parameters s) (Fin c) e m) (count : ambient.mesh.count = n)
    (reps : Finset (ℤ × ℤ)) :
    FarField.meshOf a.exterior (PotentialEntry.read a.exteriorData w.val) =
      (ReferenceInstantiation.decodedData s.base.base.base (referenceWitness s a f w).val reps ambient count).mesh := by
  rw [f.layout_eq]
  change CellMesh.decodeMesh s.base.base.base.base.base.rowShift.mesh
    (((f.reference.pipeMaps (FarField.referenceWalls s.base.base.base)).eval
      (.cons (PotentialEntry.read a.exteriorData w.val) .nil)).get .here) = _
  rw [TensorMap.pipeMaps_eval,reference_proj s a f w,referenceWalls_eval]
  rfl

section
variable (v : InputLayout s a)

private def nativeFarLayer : CellLayerData (parameters s) (Fin c) e m :=
  let x := w.val
  let B := entries s a v.shells v.offset x
  let D := replayData s a x v.reps B
  (a.cells.forReduction s a.reduction).withCharges x D (cellMesh s a x v.reps B)

private def referenceFarLayer : CellLayerData (parameters s) (Fin c) e m :=
  let x := w.val
  let B := entries s a v.shells v.offset x
  let seed := decodedData s a x v.reps B.offset
  let count := mesh_count s a x v.reps B.offset
  FarField.withExteriorCharges (FarField.onReference s.base.base.base f.reference f.bounds)
    (PotentialEntry.read a.exteriorData x)
    (ReferenceInstantiation.decodedData s.base.base.base (referenceWitness s a f w).val
      v.reps seed count)

local notation "Q" => nativeFarLayer s a f w v
local notation "W" => referenceFarLayer s a f w v

set_option maxRecDepth 2800 in
set_option maxHeartbeats 500000 in
private theorem farMesh_eq : (Q).mesh = (W).mesh := rfl
set_option maxRecDepth 2800 in
set_option maxHeartbeats 500000 in
private theorem farOrder_eq : (Q).azimuthOrder = (W).azimuthOrder := rfl
set_option maxRecDepth 2800 in
set_option maxHeartbeats 500000 in
private theorem farGiven_eq : (Q).given = (W).given := rfl
set_option maxRecDepth 2800 in
set_option maxHeartbeats 500000 in
private theorem farHessian_eq : (Q).givenHess = (W).givenHess := rfl

end

set_option maxRecDepth 2800 in
set_option maxHeartbeats 1300000 in
/-- The numerical far-field rows act on the exact reference and exterior
bounds installed in the native input tuple. -/
theorem InputLayout.farField_of_witness
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (x : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs x.val)
    (facts : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (x : (ProfileField.certificate c rs).witness),
        let P := ProfileField.shapeParams c rs x.val
        let D := (ProfileField.givenJets c rs x.val).model
        FourierReference.ConjugateKeys P D ∧ FourierReference.FlipKeys P D ∧
          FourierReference.ExactModes P D ∧ FourierReference.HessianWaves P D)
    (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
    (f : FarFieldView s a) (w : (withFarFieldChecks s a f).witness) :
    let I := v.inputs s a w.val
    FarFieldConditions I.D I.Y.farField ∧
      FarField.meshOf a.exterior (PotentialEntry.read a.exteriorData w.val) = I.D.mesh := by
  intro I
  let x := w.val
  let B := entries s a v.shells v.offset x
  let seed := decodedData s a x v.reps B.offset
  let count := mesh_count s a x v.reps B.offset
  let Q := nativeFarLayer s a f w v
  let ext := PotentialEntry.read a.exteriorData x
  let A := FarField.onReference s.base.base.base f.reference f.bounds
  let ref := referenceWitness s a f w
  let checked := referenceFarLayer s a f w v
  change FarFieldConditions Q (FarField.decode a.exterior ext) ∧ FarField.meshOf a.exterior ext = Q.mesh
  have result := FarField.farFieldConditions_of_reference agree facts s.base.base.base f.reference
    f.bounds ref ⟨ext,exterior_projection s a f w⟩ (reference_proj s a f w) v.reps seed count
  have charges : Q.charges none = checked.charges none := by
    change FarField.exteriorCharges a.exterior ext = FarField.exteriorCharges A ext
    exact congrArg (fun e => FarField.exteriorCharges e ext) f.layout_eq
  have cond : FarFieldConditions Q (FarField.decode A ext) :=
    farField_transport (A := Q) (B := checked) (farMesh_eq s a f w v) (farOrder_eq s a f w v)
      (farGiven_eq s a f w v) (farHessian_eq s a f w v) charges result
  have value : FarField.decode a.exterior ext = FarField.decode A ext :=
    congrArg (fun e => FarField.decode e ext) f.layout_eq
  exact ⟨(congrArg (FarFieldConditions Q) value.symm).mp cond,
    (mesh_of_reference s a f w seed count v.reps).trans (farMesh_eq s a f w v).symm⟩

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
