import Certificate.ModeCoverPackedPieces
import Translation.ModeCoverPieceReplay
import Translation.CoefficientCoverTables
import Translation.CoefficientEnclosureHarmonics
import Translation.WeightEnclosureReductionPrograms

namespace AlpogeBuckmaster.Translation.ModeCoverPieceReplay

open NumericalCertificates RealNode ComplexNode InstanceData CoefficientEnclosure
open WeightEnclosure WeightEnclosure.Cumulative
open ModeCover (Plane Parameter harmonicTable scalarArgs)
open ModeCoverLabels (Layout HarmonicTable PieceData)
open Breakdown Breakdown.CertCell Breakdown.CertCell.TailBand Breakdown.CellCert.GivenFields
open private scalarAt from Translation.ModeCoverPieceReplay
open private readColumn_eval from Translation.CoefficientCoverTables
open private boundsPoint weightOnPoint ignorableInputs from Certificate.ModeCoverPackedPieces

open private withInputs inputRefs liftRefs withBound withVars scalarSlot from NumericalCertificates.DSL
open private sumPositions lookup from NumericalCertificates.Real
open ComplexNode.CoordinateEvaluation (sum_scalar)
noncomputable section

set_option maxHeartbeats 800000 in
theorem packedBounds_decode (project : TensorMap [P] [CVec width]) (length : Fin width)
    (a : PieceLayout width e m) (w : Tensor P) (u : Tensor (CVec width))
    (chart : ChartParams) (hproject : project.eval (.cons w .nil) = .cons u .nil)
    (hL : chart.L0 = (u (vecCoord length)).re) :
    (packedBounds project length a).decode w = a.decode u chart := by
  have plane (p : Plane) :
      (boundsPoint project).eval (FarField.planeInput w p) = FarField.planeInput u p := by
    unfold boundsPoint
    rw [TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
    change (project.eval (.cons w .nil)).append (scalarArgs [p.1,p.2]) = _
    rw [hproject]
    rfl
  have ef (i : Fin e) : ((packedBounds project length a).decode w).epsFreq i = (a.decode u chart).epsFreq i := by
    change scalarAt ((project.pipeMaps (ExteriorCoverData.readReal (a.epsFreq i))).eval (.cons w .nil)) = _
    rw [TensorMap.pipeMaps_eval,hproject,readColumn_eval]
    rfl
  have mf (i : Fin m) : ((packedBounds project length a).decode w).muFreq i = (a.decode u chart).muFreq i := by
    change scalarAt ((project.pipeMaps (ExteriorCoverData.readReal (a.muFreq i))).eval (.cons w .nil)) = _
    rw [TensorMap.pipeMaps_eval,hproject,readColumn_eval]
    rfl
  have ei (i : Fin e) (j : Fin 4) (p : Plane) :
      ((packedBounds project length a).decode w).epsInward i j p = (a.decode u chart).epsInward i j p := by
    change scalarAt (((boundsPoint project).pipeMaps (a.epsInwardMap length i j)).eval
      (FarField.planeInput w p)) = _
    rw [TensorMap.pipeMaps_eval,plane,PieceLayout.epsInwardMap_eval length a i j u chart hL p]
    rfl
  have eo (i : Fin e) (j : Fin 4) (p : Plane) :
      ((packedBounds project length a).decode w).epsOutward i j p = (a.decode u chart).epsOutward i j p := by
    change scalarAt (((boundsPoint project).pipeMaps (a.epsOutwardMap length i j)).eval
      (FarField.planeInput w p)) = _
    rw [TensorMap.pipeMaps_eval,plane,PieceLayout.epsOutwardMap_eval length a i j u chart hL p]
    rfl
  have mi (i : Fin m) (j : Fin 4) (p : Plane) :
      ((packedBounds project length a).decode w).muInward i j p = (a.decode u chart).muInward i j p := by
    change scalarAt (((boundsPoint project).pipeMaps (a.muInwardMap length i j)).eval
      (FarField.planeInput w p)) = _
    rw [TensorMap.pipeMaps_eval,plane,PieceLayout.muInwardMap_eval length a i j u chart hL p]
    rfl
  have mo (i : Fin m) (j : Fin 4) (p : Plane) :
      ((packedBounds project length a).decode w).muOutward i j p = (a.decode u chart).muOutward i j p := by
    change scalarAt (((boundsPoint project).pipeMaps (a.muOutwardMap length i j)).eval
      (FarField.planeInput w p)) = _
    rw [TensorMap.pipeMaps_eval,plane,PieceLayout.muOutwardMap_eval length a i j u chart hL p]
    rfl
  have same (d b : PieceData e m) (h₁ : d.epsFreq = b.epsFreq) (h₂ : d.muFreq = b.muFreq)
      (h₃ : d.epsInward = b.epsInward) (h₄ : d.epsOutward = b.epsOutward)
      (h₅ : d.muInward = b.muInward) (h₆ : d.muOutward = b.muOutward) : d = b := by
    cases d; cases b; cases h₁; cases h₂; cases h₃; cases h₄; cases h₅; cases h₆; rfl
  exact same _ _ (funext ef) (funext mf) (funext fun i => funext fun j => funext (ei i j))
    (funext fun i => funext fun j => funext (eo i j)) (funext fun i => funext fun j => funext (mi i j))
    (funext fun i => funext fun j => funext (mo i j))

private theorem zeroBound_eval (P : ChartParams) (y : Space) : zeroBound.eval P y = 0 := by
  by_cases h : y = 0 <;>
    simp [zeroBound, ScalarShape.ChartBound.eval, h, ScalarShape.planeMinEval,
      Breakdown.CertCell.Instance.StepDatum.upperValue, Breakdown.CertCell.Instance.StepDatum.lowerValue]

private theorem decodeAmplitude_absent (b : BoundLayout width e m) (w : Tensor (CVec width))
    (pick : HarmonicLayout width → ChartBoundLayout width) (β : Label)
    (h : β ∉ b.labels) : decodeAmplitude b w pick β = zeroBound := by
  have missing : b.harmonics.find? (fun row => row.label == β) = none :=
    List.find?_eq_none.mpr fun row hr hit =>
      h (List.mem_toFinset.mpr (List.mem_map.mpr ⟨row,hr,by simpa using hit⟩))
  simp [decodeAmplitude,missing]

theorem packedAmplitudes_eval (s : Reduction.Layout n width c e m)
    (project : TensorMap [P] [Reduction.Data s]) (labels : Fin h → Label)
    (present : Finset Label) (j : Fin 4) (w : Tensor P) (u : Tensor (Reduction.Data s))
    (seed : Tensor (Vec (Parameters s))) (p : Plane)
    (hproject : project.eval (.cons w .nil) = .cons u .nil) :
    let W := Reduction.weightData s u
    let C := (decodeWeights s.weights.weights W).chart
    (packedAmplitudes s project labels present j).eval (.cons w (.cons seed (scalarArgs [p.1,p.2]))) =
      .cons (fun o => if labels (o 0) ∈ present then
        (decodeAmplitude s.weights.bounds W (amplitudeField j) (labels (o 0))).eval C (planePoint p)
      else 0) .nil := by
  intro W C
  unfold packedAmplitudes
  rw [amplitudeVector_eval]
  apply congrArg (fun f : Tensor (Vec h) => (Tuple.cons f .nil : Tuple Tensor [Vec h]))
  funext o
  let β := labels (o 0)
  change scalarAt ((if β ∈ present then (weightOnPoint s project).pipeMaps
    (paddedHarmonicMap s.weights.weights.length s.weights.bounds (amplitudeField j) β)
    else .bind (t := R0) (∑ᵀ over [] => 0) (.ret (.cons .here .nil))).eval _) =
      if β ∈ present then (decodeAmplitude s.weights.bounds W (amplitudeField j) β).eval C (planePoint p) else 0
  by_cases hβ : β ∈ present
  · simp only [hβ, ite_true, TensorMap.pipeMaps_eval]
    have point : (weightOnPoint s project).eval (.cons w (.cons seed (scalarArgs [p.1,p.2]))) =
        harmonicQuery W (planePoint p) := by
      simp only [weightOnPoint,TensorMap.pairMaps_eval,TensorMap.pipeMaps_eval]
      change ((weightInput s).eval (project.eval (.cons w .nil))).append
        ((FarField.planePointMap P).eval (FarField.planeInput w p)) = _
      rw [hproject,weightInput_eval,FarField.planePointMap_eval]
      rfl
    rw [point,paddedHarmonicMap_eval _ _ _ _ _ _ C rfl]
    by_cases h' : β ∈ s.weights.bounds.labels
    · rw [ite_eq_left h']
      rfl
    · rw [ite_eq_right h', decodeAmplitude_absent _ _ _ _ h', zeroBound_eval]
      rfl
  · simp only [hβ, ite_false, scalarAt, TensorMap.eval, Step.eval, withVars,
      selectTensors, sumPositions, Expr.eval, Tuple.get]
    rfl

private theorem dummyArgs_eval (s : Reduction.Layout n width c e m) (w : Tensor P)
    (seed : Tensor (Vec (Parameters s))) :
    (ignorableInputs s).eval (.cons w (.cons seed .nil)) = enclosureTests seed 0 0 0 0 (0,0) := by
  simp [ignorableInputs,enclosureTests,TensorMap.eval,Step.eval,withInputs,inputRefs,
    liftRefs,withBound,withVars,selectTensors,sumPositions,Expr.eval,Tuple.get]
  funext o
  change (0 : ℝ) = (0 : Space) (o 0)
  rfl

/-- Exact source agreement for the common projected parameter, with equations
for the public paper projections read by the frequency and amplitude rows. -/
def packedSources_links (s : Reduction.Layout n width c e m)
    (project : TensorMap [P] [Reduction.Data s]) (cover : Layout e m)
    (present : Finset Label) (w : Tensor P) (u : Tensor (Reduction.Data s))
    (D : CellLayerData (Parameters s) (Fin c) e m)
    (seed : Parameter D → Tensor (Vec (Parameters s)))
    (hproject : project.eval (.cons w .nil) = .cons u .nil)
    (hseed : ∀ q : Parameter D, enclosureParameter (shiftLayout s) (shiftData s u) (seed q) = q.val)
    (hperiod : ∀ q : Parameter D, D.cert.period q = ShapeValues.periodAt (shiftLayout s) (shapeData s u) q)
    (heps : ∀ q : Parameter D, ∀ i, ((D.pieces q).epsP i).frame = frameAt s.weights.epsFrame (Reduction.weightData s u) q i)
    (hmu : ∀ q : Parameter D, ∀ i, ((D.pieces q).muP i).frame = frameAt s.weights.muFrame (Reduction.weightData s u) q i)
    (hsupport : ∀ q : Parameter D, (D.bounds q).harmonics = present)
    (hamp : ∀ q : Parameter D, ∀ j β y,
      let W := Reduction.weightData s u
      let C := (decodeWeights s.weights.weights W).chart
      (ampOf (D.bounds q) j) β y = (decodeAmplitude s.weights.bounds W (amplitudeField j) β).eval C y) :
    SourceLinks w D (harmonicTable cover) (packedSources s project (harmonicTable cover).label present) where
  seed := seed
  period q := by
    simp only [packedSources, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
    change (periodQuery s).eval ((project.eval (.cons w .nil)).append
      ((ignorableInputs s).eval (.cons w (.cons (seed q) .nil)))) = _
    rw [hproject,dummyArgs_eval]
    change (periodQuery s).eval (WeightEnclosure.Cumulative.query s u (seed q) 0 0 0 0 (0,0)) = _
    rw [periodQuery_eval,hseed q,hperiod q]
    rfl
  epsFrame i q := by
    simp only [packedSources, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
    change (frameQuery s s.weights.epsFrame i).eval ((project.eval (.cons w .nil)).append
      ((ignorableInputs s).eval (.cons w (.cons (seed q) .nil)))) = _
    rw [hproject,dummyArgs_eval]
    change (frameQuery s s.weights.epsFrame i).eval (WeightEnclosure.Cumulative.query s u (seed q) 0 0 0 0 (0,0)) = _
    rw [frameQuery_eval,hseed q,heps q i]
    rfl
  muFrame i q := by
    simp only [packedSources, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
    change (frameQuery s s.weights.muFrame i).eval ((project.eval (.cons w .nil)).append
      ((ignorableInputs s).eval (.cons w (.cons (seed q) .nil)))) = _
    rw [hproject,dummyArgs_eval]
    change (frameQuery s s.weights.muFrame i).eval (WeightEnclosure.Cumulative.query s u (seed q) 0 0 0 0 (0,0)) = _
    rw [frameQuery_eval,hseed q,hmu q i]
    rfl
  amplitudes j q p := by
    change (packedAmplitudes s project (harmonicTable cover).label present j).eval
      (.cons w (.cons (seed q) (scalarArgs [p.1,p.2]))) = _
    rw [packedAmplitudes_eval s project _ present j w u (seed q) p hproject]
    congr 1
    funext o
    simp only [ModeCoverLabels.HarmonicTable.amplitudes,hsupport q,hamp q]

/-- Replay the six strict residual families against the public decoder used
by the coefficient floor and coercivity rows. -/
def localPieces_packed (w : Tensor P) (D : CellLayerData k C e m) (cover : Layout e m)
    (bucket : cover.Bucket) (x : Sources P k e m (Fintype.card cover.harmonics))
    (links : SourceLinks w D (harmonicTable cover) x)
    (project : TensorMap [P] [CVec width]) (length : Fin width) (piece : PieceLayout width e m)
    (u : Tensor (CVec width)) (chart : ChartParams)
    (hproject : project.eval (.cons w .nil) = .cons u .nil)
    (hL : chart.L0 = (u (vecCoord length)).re)
    (g : Region P FarField.PlaneTests) (Z : Set Plane)
    (admits : ∀ p ∈ Z, ∀ ε > 0, g.Mem w (FarField.planeTests ε p))
    (pass : ∀ ι, cover.representative bucket = some ι →
      LabelPasses w cover ι (harmonicTable cover) x (packedBounds project length piece) g) :
    ModeCover.LocalPieces w D cover bucket Z (piece.decode u chart) := by
  rw [←packedBounds_decode project length piece w u chart hproject hL]
  exact localPieces_of_passes w D cover bucket x links _ g Z admits pass

end
end AlpogeBuckmaster.Translation.ModeCoverPieceReplay
