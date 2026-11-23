import Translation.InstanceDataReduction

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction
open NumericalCertificates ComplexNode Breakdown Breakdown.CertCell Breakdown.CellLayerSystem WeightEnclosure
noncomputable section

theorem harmonics_eq (s : Layout n width c nE nM) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) (Fin c) nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) (q : Fin (parameters s) → ℝ) :
    let cell := ReferenceInstantiation.cellData s.base.base.base (ReductionView.referenceData s.base s.model w)
    ((decodedData s w reps D count B).bounds q).harmonics =
      ShapeValues.harmonics (rowLayout s).rowShift.shift (ShapeCandidate.shapeData (rowLayout s) cell) reps :=
  rfl

private theorem withWeightBounds_of_fields (s : WeightEnclosure.Layout width c nE nM)
    (b : BoundLayout width nE nM) (w : Tensor (CVec width)) (d : CellLayerData k (Fin c) nE nM)
    (E : (Fin k → ℝ) → Fin nE → ℝ) (M : (Fin k → ℝ) → Fin nM → ℝ)
    (hc : d.coercivity = (decodeWeights s w).c)
    (hp : d.pieces = fun q => (decodeWeights s w).pieces (E q) (M q)
      (fun β => (decodeChartBound (b.epsSpeed β) w).eval (decodeWeights s w).chart)
      (fun β => (decodeChartBound (b.muSpeed β) w).eval (decodeWeights s w).chart))
    (hm : d.cert.model = fun _ => d.given)
    (hb : d.bounds = fun _ => (decodeBoundValues b w (decodeWeights s w).chart).bounds) :
    withWeightBounds s b w d E M = d := by
  dsimp only [withWeightBounds]
  rw [← hm, ← hp, ← hb, ← hc]

set_option maxHeartbeats 1400000 in
/-- Reinstalling the weight view gives the exact same reduction data when its
finite harmonic catalog agrees with the decoder's closed catalog. Coercivity
and mode coercivity agree by the packed checks. -/
theorem withWeightBounds_eq (s : Layout n width c nE nM) (w : (certificate s).witness)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) (Fin c) nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) :
    let d := decodedData s w.val reps D count B
    let x := paperInstance s w.val
    (decodeBoundValues s.weights.bounds (weightData s w.val) x.weights.chart).harmonics =
      (d.bounds 0).harmonics →
    withWeightBounds s.weights.weights s.weights.bounds (weightData s w.val) d x.epsFrame x.muFrame = d := by
  intro d x labels
  let row := rowLayout s
  let t := row.rowShift.shift
  let r := ReductionAdjoint.reductionData s.base (root s w.val)
  let cell := ReferenceInstantiation.cellData s.base.base.base (ReductionCandidate.reference s.base.base.base r)
  let v := instanceView s w.val
  let b := ReductionAdjoint.baseData s.base (root s w.val)
  have hcell : coupledCell row v = cell := ReductionView.coupledCell_eq s.base s.model w.val
  let mw := modelWitness s w
  let fw := ModelLink.instanceWitness (modelLayout s) s.weights s.forms (modes s) (modelPins s) mw
  let cw := fullCoupledWitness row s.weights s.forms (modes s) (modelPins s) fw
  let ww := coupledWeightWitness row s.weights (modes s) (modelPins s) cw
  let box := ShapeCandidate.baseWitness row (CellConstants.shapeWitness row
    (cellWitness row (modes s) (coupledCellWitness row s.weights (modes s) (modelPins s) cw)))
  let shift := RowShift.shiftWitness row.rowShift (RowActuators.rowShiftWitness row box)
  have fixed := ShiftEnclosure.scalar_fixed t shift .coercivity 3 50 (by decide)
  have hc : d.coercivity = x.weights.c := by
    change ShiftEnclosure.packedEntry (RowActuators.shiftTable row (ShapeCandidate.baseData row cell))
      0 ScalarField.coercivity.column = x.weights.c
    rw [← hcell]
    exact fixed.trans (weightCoercivity s.weights ww).symm
  have mu := coupled_cMu row s.weights (modes s) (modelPins s) cw
  change x.weights.cμ =
    ShiftEnclosure.packedEntry (RowActuators.shiftTable row (ShapeCandidate.baseData row (coupledCell row v)))
      0 ScalarField.cMu.column at mu
  have hp : d.pieces = fun q => x.weights.pieces (x.epsFrame q) (x.muFrame q) x.epsSpeed x.muSpeed := by
    funext q
    change {x.weights.pieces (x.epsFrame q) (x.muFrame q) x.epsSpeed x.muSpeed with
      cμ := ShiftEnclosure.packedEntry (RowActuators.shiftTable row (ShapeCandidate.baseData row cell))
       0 ScalarField.cMu.column} = _
    rw [← hcell, ← mu]
    rfl
  have hm : d.cert.model = fun _ => d.given := by
    change (fun _ => ShiftEnclosure.referenceAt t (FrozenEnclosureCandidate.shiftTable s.base.base b)) =
      fun _ => ShiftEnclosure.referenceAt t
        (InstantiationCandidate.shiftTable s.base.base.base (ReductionCandidate.core s.base.base.base r))
    rw [FrozenEnclosureCandidate.shiftTable_eq]
    rfl
  let V := decodeBoundValues s.weights.bounds (weightData s w.val) x.weights.chart
  have hb : d.bounds = fun _ => V.bounds := by
    change (fun _ => {V.bounds with harmonics := (d.bounds 0).harmonics}) = _
    change V.bounds.harmonics = (d.bounds 0).harmonics at labels
    rw [← labels]
  exact withWeightBounds_of_fields s.weights.weights s.weights.bounds (weightData s w.val)
    d x.epsFrame x.muFrame hc hp hm hb

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction
