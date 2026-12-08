import Translation.InstanceDataReductionNative

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates RealNode ComplexNode
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation
open ShiftEnclosure (packedEntry)
open WeightEnclosure (decodeWeights decodeBoundValues decodeChartBound)
open private flag from Auxiliary.ParameterDomain
noncomputable section

private def readScalar (f : TensorMap [P] [R0]) (w : Tensor P) : ℝ :=
  PotentialEntry.read f w (fun i => i.elim0)

private abbrev scalar (s : Reduction.Layout n width c e m) (u : Tensor (Reduction.Data s))
    (f : ScalarField) : ℝ :=
  packedEntry (shift s u) 0 f.column

private def adjointOffset (active : Finset (Fin k)) (radius scale : Fin k → ℝ)
    (stiffRadius : ℝ) (O : OffsetExpansionEntry k) (j : Fin k) : ℝ :=
  let args : Tuple Tensor [Flags k, Vec k, Vec k, R0, Vec k, Vec k, Mat k k, Mat k k,
      Offset.Cubes k, Offset.Cubes k, R0, Vec k] :=
    .cons (fun u => flag active (u 0))
    (.cons (fun u => radius (u 0)) (.cons (fun u => scale (u 0)) (.cons (fun _ => stiffRadius)
      (.cons (fun u => O.offsetCentre (u 0)) (.cons (fun u => O.centreErr (u 0))
        (.cons (fun u => O.offsetLinear (u 0) (u 1)) (.cons (fun u => O.linearErr (u 0) (u 1))
          (.cons (fun u => O.offsetQuad (u 0) (u 1) (u 2)) (.cons (fun u => O.quadErr (u 0) (u 1) (u 2))
            (.cons (fun _ => O.farDefect) (.cons (fun u => O.farAdjoint (u 0)) .nil)))))))))))
  ((Offset.sum k).eval args).get .here (vecCoord j)

private abbrev pins (s : Reduction.Layout n width c e m) (u : Tensor (Reduction.Data s)) :=
  (LinkedPotentials.potentials s.base.base (potentialData s u)).pins

set_option maxHeartbeats 1000000 in
private def certificateData (s : Reduction.Layout n width c e m) (a : Sources s P) (w : Tensor P)
    (O : OffsetExpansionEntry (parameters s)) : ExtendedCertificateData (parameters s) :=
  let u := a.data w
  let inst := s.base.base.base
  let t := (rowLayout s).rowShift.shift
  let v := scalar s u
  let S := shift s u
  let r := rowData s u
  let row := rows s u
  let profile := InstantiationCandidate.profile inst (core s u)
  let pressure := InstantiationCandidate.decodePressure inst (core s u)
  let act := ActuatorSupport.shapeEntry (RowActuators.supportLayout (rowLayout s))
    (LinkedPotentials.rowCandidate inst (ReductionAdjoint.reductionData s.base (root s u))) (shape s u)
  let adj := AdjointCandidate.decodeAdjoint inst.base (InstantiationCandidate.baseData inst (core s u))
  let ζ := ReductionAdjoint.enclosureData s.base (root s u)
  let pin := (pins s u).pinField
  let affine := offset s u O
  let radius (i : Fin (parameters s)) := packedEntry S (ShiftEnclosure.offRadius t) i.val
  let scale (i : Fin (parameters s)) := packedEntry S (ShiftEnclosure.offScale t) i.val
  let caps := PotentialEntry.read a.defectCaps w
  { symmetries := modeSymmetries ProfileKey.azimuthOrder
    period := fun q => ((Offset.affineAt affine q).get .here (fun i => i.elim0))⁻¹
    profile := ShiftEnclosure.familyAt t S
    profileSecondDeriv := profile.secondDeriv
    pressureGrad := fun q σ y => gradient (fun z => pressure.pressure profile q σ z - ‖profile.field q σ z‖ ^ 2 / 2) y
    multiplier := fun q i => (Offset.affineAt affine q).get (.next .here) (vecCoord i)
    target := fun q i => pinValue (pin i) (fun σ y => fderiv ℝ (ShiftEnclosure.familyAt t S q σ) y)
    actuator := fun i => shapeInfoField (act.actuatorParams i) (act.actuators i)
    pin := pin
    multiplierWeight := v .multiplierWeight
    model := fun _ => ShiftEnclosure.referenceAt t
      (FrozenEnclosureCandidate.shiftTable s.base.base (ReductionAdjoint.baseData s.base (root s u)))
    gapSize := v .gapSize
    formShift := v .formShift
    rowCount := Fintype.card (RowFamily.RowIndex (rowLayout s).rowShift.rows)
    rowField := row.rowFieldOf (mesh s u).box (rowLayout s).rowShift.rows.azimuthOrder
    rowWeight := row.rowWeightOf (packedEntry (RowShift.shiftData (rowLayout s).rowShift r) 0 ScalarField.coercivity.column)
    rowBound := packedEntry (RowShift.shiftData (rowLayout s).rowShift r) 0 ScalarField.rowBound.column
    weight := v .weight
    weightFn := fun _ => packedEntry (ShapeValues.shiftData t
      (LinkedInstantiation.freqTable inst (core s u))) 0 ScalarField.weight.column
    weightMax := v .weightMax
    coerciveL2 := v .coerciveL2
    coercivePin := v .coercivePin
    coerciveTotal := v .coerciveTotal
    decay := readScalar a.decay w
    periodMax := v .periodMax
    twist := CertificateScalars.decodeTwist (v .twist)
    actuatorBound := v .actuatorBound
    modelFormBound := packedEntry
      (FrozenEnclosureCandidate.shiftTable s.base.base (ReductionAdjoint.baseData s.base (root s u)))
      0 ScalarField.modelFormBound.column
    formBound := v .formBound
    defectBound := fun _ => caps (vecCoord 0)
    defectRowBound := fun _ => caps (vecCoord 1)
    defectMax := v .defectMax
    sizeBound := v .sizeBound
    supBound := v .supBound
    frame := frameMatrix (Frame.decode (ShiftEnclosure.planes t S) 0)
    scale := scale
    radius := radius
    stiffRadius := v .stiffRadius
    adjointSet := ShiftEnclosure.adjoints t
    adjoint := fun j _ => shapeInfoField adj.params (adj.field j)
    coupling := fun _ => AdjointLinks.pinCoef (linked s u)
    adjointDefect := fun j => AdjointDefectScalars.cap a.adjointDefects w j .total
    adjointL2 := fun j => AdjointEnclosure.adjointL2 (ReductionAdjoint.enclosure s.base) ζ (vecCoord j)
    adjointQuad := fun j => AdjointEnclosure.adjointQuad (ReductionAdjoint.enclosure s.base) ζ (vecCoord j)
    adjointOffset := adjointOffset (ShiftEnclosure.adjoints t) radius scale (v .stiffRadius) affine
    stiffNorm := v .stiffNorm
    stiffOffset := v .stiffOffset }

set_option maxHeartbeats 1000000 in
/-- Decode the full paper layer from the native mesh, row, scalar, model and
analytic table views. The input offset supplies only the coefficients and
bounds not overwritten by the common affine period and multiplier. -/
def decodedData (s : Reduction.Layout n width c e m) (a : Sources s P) (w : Tensor P)
    (reps : Finset (ℤ × ℤ)) (O : OffsetExpansionEntry (parameters s)) :
    CellLayerData (parameters s) (Fin c) e m :=
  let u := a.data w
  let t := (rowLayout s).rowShift.shift
  let F := shape s u
  let x := paperInstance s u
  let table := weightData s u
  let W := decodeWeights s.weights.weights table
  let b := s.weights.bounds
  { cert := certificateData s a w O
    pieces := fun q => { W.pieces (x.epsFrame q) (x.muFrame q)
        (fun i => (decodeChartBound (b.epsSpeed i) table).eval W.chart)
        (fun i => (decodeChartBound (b.muSpeed i) table).eval W.chart) with
        cμ := scalar s u .cMu }
    bounds := fun _ => { (decodeBoundValues b table W.chart).bounds with
        harmonics := ShapeValues.harmonics t (LinkedInstantiation.freqTable s.base.base.base (core s u)) reps }
    given := ShiftEnclosure.referenceAt t (shift s u)
    givenHess := knotZeroHess F.params F.model
    givenLabels := ShapeValues.referenceHarmonics t (LinkedInstantiation.freqTable s.base.base.base (core s u))
    azimuthOrder := (InstantiationCandidate.profile s.base.base.base (core s u)).params.azimuthOrder
    mesh := mesh s u
    rows := rows s u
    model := InstanceModel.model s.model (polynomialData s u)
    modelErrors := InstanceModel.errors s.model (polynomialData s u)
    charges := charges s a w
    pinValues := fun i => PotentialEntry.decodePinCells
      ((LinkedPotentials.potentialLayout s.base.base).pinCells i) (potentialData s u)
    actuatorValues := a.actuator.decode w
    coercivity := scalar s u .coercivity
    formCoercivity := readScalar a.formCoercivity w
    pinWeight := scalar s u .pinWeight }

set_option maxHeartbeats 700000 in
theorem mesh_count (s : Reduction.Layout n width c e m) (a : Sources s P) (w : Tensor P)
    (reps : Finset (ℤ × ℤ)) (O : OffsetExpansionEntry (parameters s)) :
    (decodedData s a w reps O).mesh.count = n := rfl

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
