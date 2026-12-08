import Translation.CoefficientCoverPoints
import Translation.CoefficientEnclosureResolved
import Translation.CoefficientCoverDomains
import Translation.CellReductionContinuum
import Translation.WeightEnclosureReductionSamples
import Translation.InstanceDataReductionEvalArgs
import Auxiliary.InstanceDataWeightMirror

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure

open NumericalCertificates RealNode ComplexNode ModeCover InstanceData
open WeightEnclosure WeightEnclosure.Cumulative
open Breakdown Breakdown.CertCell Breakdown.CertCell.Instance Breakdown.CellLayerSystem
open TensorMap (pipeMaps_eval)
open private wallInput_read from Translation.InstanceDataReductionEvalArgs
open private readColumn_eval from Translation.CoefficientCoverTables
open scoped ContDiff
set_option maxHeartbeats 1200000

noncomputable section

variable {c : ℕ}

private def replay {input : List TensorTy} {shapes : List NumericalCertificates.Shape}
    (guard : Region P Q) (values : TensorMap (P :: Q) input)
    (kernel : TensorMap input (shapes.map fun s => ⟨.real,s⟩))
    (w : Tensor P) (args : A → Tuple Tensor input) (encode : A → Tuple Tensor Q)
    (admits : ∀ a, guard.Mem w (encode a))
    (evalEq : ∀ a, values.eval (.cons w (encode a)) = args a)
    (pass : ∀ q, guard.Mem w q → (ModeCover.checked guard values kernel).conclusion.Mem w q) :
    Replay w kernel args where
  queries := Q
  domain := guard
  values := values
  encode := encode
  admits := admits
  eval_eq := evalEq
  checks := pass

def reductionCoverModel (s : Reduction.Layout n width c e m)
    (w : Tensor (Reduction.Data s)) (reps : Finset ModeCoverLabels.Label)
    (D : CellLayerData (Parameters s) (Fin c) e m) (count : D.mesh.count = n)
    (B : ReductionEntries (Parameters s)) : CellLayerData (Parameters s) (Fin c) e m :=
  let X := Reduction.paperInstance s w
  withWeightBounds s.weights.weights s.weights.bounds (Reduction.weightData s w)
    (Reduction.decodedData s w reps D count B) X.epsFrame X.muFrame

def reductionCoverLabels (s : Reduction.Layout n width c e m) (K : Fin n) :
    Finset ModeCoverLabels.Label :=
  let cell := (Reduction.rowLayout s).rowShift.rows.mesh.cells K
  cell.resolved ∪ cell.band

theorem reductionCoverMesh (s : Reduction.Layout n width c e m)
    (w : Tensor (Reduction.Data s)) (reps : Finset ModeCoverLabels.Label)
    (D : CellLayerData (Parameters s) (Fin c) e m) (count : D.mesh.count = n)
    (B : ReductionEntries (Parameters s)) (parent : Tensor P)
    (project : TensorMap [P] [Reduction.Data s])
    (hProject : project.eval (.cons parent .nil) = .cons w .nil) :
    (reductionCoverModel s w reps D count B).mesh =
      CellMesh.decodeMesh (Reduction.rowLayout s).rowShift.rows.mesh
        (ModeCoverData.wallsAt (project.pipeMaps (Reduction.wallInput s)) parent) := by
  unfold ModeCoverData.wallsAt
  rw [pipeMaps_eval,hProject]
  change (Reduction.decodedData s w reps D count B).mesh =
    CellMesh.decodeMesh (Reduction.rowLayout s).rowShift.rows.mesh
      (PotentialEntry.read (Reduction.wallInput s) w)
  rw [wallInput_read]
  exact Reduction.decodedMesh_eq s w reps D count B

theorem reductionCoverCount (s : Reduction.Layout n width c e m)
    (w : Tensor (Reduction.Data s)) (reps : Finset ModeCoverLabels.Label)
    (D : CellLayerData (Parameters s) (Fin c) e m) (count : D.mesh.count = n)
    (B : ReductionEntries (Parameters s)) :
    (reductionCoverModel s w reps D count B).mesh.count = n :=
  congrArg (fun mesh : Breakdown.CertCell.CellMesh => mesh.count)
    (Reduction.decodedMesh_eq s w reps D count B)

/-- The numeric residual programs and the piece proofs replay on a single
candidate, decoding the same chart, parameter, and cover table. -/
def coverChecks_of_pass (s : Reduction.Layout n width c e m)
    (p : EnclosurePrograms (Reduction.Data s) (Parameters s) e m)
    (reps : Finset ModeCoverLabels.Label) (w : (certificate s p reps).witness)
    (D : CellLayerData (Parameters s) (Fin c) e m) (count : D.mesh.count = n)
    (B : ReductionEntries (Parameters s)) (layout : ModeCoverLabels.Layout e m)
    (project : TensorMap [P] [Reduction.Data s]) (tables : TensorMap [P] [CVec tableWidth])
    (a : CoverTableLayout tableWidth n layout) (parent : Tensor P) (table : Tensor (CVec tableWidth))
    (hProject : project.eval (.cons parent .nil) = .cons w.val .nil)
    (hTables : tables.eval (.cons parent .nil) = .cons table .nil)
    (pass : CoverPass s project tables a (LabelAlignment.classes s.weights.weights layout)
      (reductionCoverLabels s) parent) :
    let d := Reduction.decodedData s w.val reps D count B
    let V := reductionCoverModel s w.val reps D count B
    let chart := (decodeWeights s.weights.weights (Reduction.weightData s w.val)).chart
    let A := (a.reindex (reductionCoverCount s w.val reps D count B)).decode (D := V) table chart
    let cls := LabelAlignment.classes s.weights.weights layout
    let X := Reduction.paperInstance s w.val
    (∀ i, LocalPieces parent V layout (CoverData.bucket i) (A.region i) (A.pieces i)) →
    chart.L0 = (table (vecCoord a.length)).re →
    0 < chart.L0 →
    CoverChecks parent V layout cls A (CoverSamples.packed s.weights.weights s.weights.bounds
      (Reduction.weightData s w.val) d X.epsFrame X.muFrame layout cls A) := by
  intro d V chart A cls X pieces hLength hPos
  let walls := project.pipeMaps (Reduction.wallInput s)
  let wallLayout := (Reduction.rowLayout s).rowShift.rows.mesh
  let hc : V.mesh.count = n := reductionCoverCount s w.val reps D count B
  have hMesh : V.mesh = CellMesh.decodeMesh wallLayout (ModeCoverData.wallsAt walls parent) :=
    reductionCoverMesh s w.val reps D count B parent project hProject
  let k := Parameters s
  let params (σ : Tensor (Vec k)) := enclosureParameter (shiftLayout s) (shiftData s w.val) σ
  have chooseSeed (q : Parameter V) : ∃ σ : Tensor (Vec k), params σ = q.val :=
    exists_seed s (baseWitness s p w) reps D count B q.val q.property
  let seed (q : Parameter V) := Classical.choose (chooseSeed q)
  have seed_eq (q : Parameter V) : params (seed q) = q.val :=
    Classical.choose_spec (chooseSeed q)
  have zeroSeed : Tensor (Vec k) := fun _ => 0
  have label_mem (K : Fin V.mesh.count) (ι : ResolvedLabel V K) :
      ι.val ∈ reductionCoverLabels s (Fin.cast hc K) := by
    obtain ⟨label,member⟩ := ι
    rw [decodedMesh_resolved_cast V.mesh wallLayout _ hc hMesh K,
      decodedMesh_band_cast V.mesh wallLayout _ hc hMesh K] at member
    exact member
  have resolvedAdmits (K : Fin V.mesh.count) (point : (V.mesh.box K).rect)
      (ε : Slack) (σ : Tensor (Vec k)) :
      (ModeCoverData.withSeed k (resolvedSpatialGuard walls (Fin.cast hc K))).Mem parent
        (.cons σ (FarField.planeTests ε point)) := by
    rw [ModeCoverData.withSeed_mem,
      resolvedSpatialGuard_decoded_mem walls wallLayout parent V hc hMesh K]
    exact ⟨ε.property, point.property⟩
  have floorEval : (tables.pipeMaps a.floorMap).eval (.cons parent .nil) = scalarArgs [A.floor] := by
    rw [pipeMaps_eval,hTables]
    exact (a.reindex hc).floorMap_eval table chart
  have resolvedFloorEval : (tables.pipeMaps a.resolvedFloorMap).eval (.cons parent .nil) =
      scalarArgs [A.resolvedFloor] := by
    rw [pipeMaps_eval,hTables]
    exact (a.reindex hc).resolvedFloorMap_eval table chart
  have lowerEval (K : Fin V.mesh.count) (ι : ResolvedLabel V K) :
      (tables.pipeMaps (a.resolvedMap (Fin.cast hc K) ι)).eval (.cons parent .nil) =
        coefficientOutputs (A.resolvedLow K ι) := by
    rw [pipeMaps_eval,hTables]
    exact a.resolvedMap_eval table (Fin.cast hc K) ι
  refine ⟨pieces, ?_, ?_, ?_⟩
  · intro i
    let row := CoverRow.ofIndex hc i
    let guard := ModeCoverData.withSeed k (coverSpatialGuard walls tables a row)
    let value := packedSetCoefficientMap s project tables layout row.bucket (cls row.bucket)
      a.length (row.piece a)
    refine replay (shapes := [[],[],[],[],[]]) guard (coverFloorValues k (tables.pipeMaps a.floorMap) value)
      floorTest parent _ (fun q => .cons (seed q.1) (FarField.planeTests q.2.2 q.2.1)) ?_ ?_ (pass.floor row)
    · intro q
      rw [ModeCoverData.withSeed_mem, coverSpatialGuard_mem walls tables a wallLayout parent table
        hTables V hc hMesh chart i]
      exact ⟨q.2.2.property,q.2.1.property⟩
    · intro q
      apply coverFloorValues_eval _ _ _ _ _ _ _ _ _ floorEval
      have he := packedSetCoefficientMap_eval s project tables layout row.bucket (cls row.bucket)
        a.length (row.piece a) parent w.val table reps D count B (seed q.1) q.2.2 q.2.1
        hProject hTables hLength hPos
      dsimp only at he
      rw [show enclosureParameter (shiftLayout s) (shiftData s w.val) (seed q.1) = q.1.val
        from seed_eq q.1] at he
      refine he.trans ?_
      rw [CoverRow.ofIndex_bucket hc i, CoverRow.ofIndex_piece a hc i,
        (a.reindex hc).piecesAt_decode table chart i]
      rfl
  · intro K ι
    let J := Fin.cast hc K
    let guard := ModeCoverData.withSeed k (resolvedSpatialGuard walls J)
    let value := (coefficientParent s project).pipeMaps (packedResolvedCoefficientMap s ι)
    let lower := tables.pipeMaps (a.resolvedMap J ι)
    refine replay (shapes := [[],[],[],[],[]]) guard (coverResolvedValues k lower value) resolvedTest
      parent _ (fun q => .cons (seed q.1) (FarField.planeTests q.2.2 q.2.1))
      (fun q => resolvedAdmits K q.2.1 q.2.2 (seed q.1)) ?_ (pass.resolved J ι (label_mem K ι))
    intro q
    apply coverResolvedValues_eval _ _ _ _ _ _ _ _ _ (lowerEval K ι)
    have he := packedResolvedCoefficientMap_eval s w.val reps D count B
      (seed q.1) q.2.2 ι q.2.1 hPos
    dsimp only at he
    rw [show enclosureParameter (shiftLayout s) (shiftData s w.val) (seed q.1) = q.1.val
      from seed_eq q.1, resolvedProgramData_coefficients] at he
    simpa only [value, pipeMaps_eval, coefficientParent_eval s project parent w.val _ _ _ hProject,
      CoverSamples.packed] using he
  · intro K ι
    let J := Fin.cast hc K
    let guard := ModeCoverData.withSeed k (resolvedSpatialGuard walls J)
    let take : TensorMap (CoverInputs P k) [P] := .ret (.cons .here .nil)
    let value := (take.pipeMaps tables).pipeMaps (a.resolvedMap J ι)
    refine replay (shapes := [[],[],[],[],[]]) guard
      (coverFloorValues k (tables.pipeMaps a.resolvedFloorMap) value) floorTest
      parent _ (fun q => .cons zeroSeed (FarField.planeTests q.2 q.1))
      (fun q => resolvedAdmits K q.1 q.2 zeroSeed) ?_ (pass.resolvedFloor J ι (label_mem K ι))
    intro q
    apply coverFloorValues_eval _ _ _ _ _ _ _ _ _ resolvedFloorEval
    simp only [value,pipeMaps_eval]
    change (a.resolvedMap J ι).eval (tables.eval (.cons parent .nil)) = _
    rw [← pipeMaps_eval]
    exact lowerEval K ι

/-- Compare the two projections of the chart length used by the same
coefficient queries. -/
def coverLengthCheck (s : Reduction.Layout n width c e m)
    (project : TensorMap [P] [Reduction.Data s]) (tables : TensorMap [P] [CVec tableWidth])
    (length : Fin tableWidth) : Region P [R0] :=
  InstanceDataWeightMirror.equalityCheck
    ((project.pipeMaps (weightInput s)).pipeMaps (ExteriorCoverData.readReal s.weights.weights.length))
    (tables.pipeMaps (ExteriorCoverData.readReal length))

theorem coverLength_eq_of_check (s : Reduction.Layout n width c e m)
    (project : TensorMap [P] [Reduction.Data s]) (tables : TensorMap [P] [CVec tableWidth])
    (length : Fin tableWidth) (parent : Tensor P) (w : Tensor (Reduction.Data s))
    (table : Tensor (CVec tableWidth))
    (hProject : project.eval (.cons parent .nil) = .cons w .nil)
    (hTables : tables.eval (.cons parent .nil) = .cons table .nil)
    (pass : ∀ ε : ℝ, 0 < ε → (coverLengthCheck s project tables length).Mem parent (scalarArgs [ε])) :
    (decodeWeights s.weights.weights (Reduction.weightData s w)).chart.L0 =
      (table (vecCoord length)).re := by
  have h := InstanceDataWeightMirror.equality_of_check
    ((project.pipeMaps (weightInput s)).pipeMaps (ExteriorCoverData.readReal s.weights.weights.length))
    (tables.pipeMaps (ExteriorCoverData.readReal length)) parent pass
  rw [pipeMaps_eval,pipeMaps_eval,pipeMaps_eval,hProject,hTables,weightInput_eval,
    readColumn_eval,readColumn_eval] at h
  let o : Coord [] := fun j => Fin.elim0 j
  exact congrFun h o

/-- The native cover residuals and the finite label check supply the
coefficient portion of the continuum conditions for the projected model. -/
theorem continuum_of_coverPass (s : Reduction.Layout n width c e m)
    (p : EnclosurePrograms (Reduction.Data s) (Parameters s) e m)
    (reps : Finset ModeCoverLabels.Label) (w : (certificate s p reps).witness)
    (D : CellLayerData (Parameters s) (Fin c) e m) (count : D.mesh.count = n)
    (B : ReductionEntries (Parameters s)) (N : CoerciveNumbers)
    (read : PresentsEnclosure p w.val (Reduction.decodedData s w.val reps D count B)
      (ReductionAdjoint.numbers s.base (Reduction.root s w.val) N))
    (layout : ModeCoverLabels.Layout e m)
    (project : TensorMap [P] [Reduction.Data s]) (tables : TensorMap [P] [CVec tableWidth])
    (a : CoverTableLayout tableWidth n layout) (parent : Tensor P) (table : Tensor (CVec tableWidth))
    (hProject : project.eval (.cons parent .nil) = .cons w.val .nil)
    (hTables : tables.eval (.cons parent .nil) = .cons table .nil)
    (pass : CoverPass s project tables a (LabelAlignment.classes s.weights.weights layout)
      (reductionCoverLabels s) parent)
    (ts : Tuple Tensor T) (labels : (labelCheck s reps layout).Mem parent ts) :
    let d := Reduction.decodedData s w.val reps D count B
    let V := reductionCoverModel s w.val reps D count B
    let W := decodeWeights s.weights.weights (Reduction.weightData s w.val)
    let A := (a.reindex (reductionCoverCount s w.val reps D count B)).decode (D := V) table W.chart
    (∀ i, LocalPieces parent V layout (CoverData.bucket i) (A.region i) (A.pieces i)) →
    (∀ ε : ℝ, 0 < ε → (coverLengthCheck s project tables a.length).Mem parent (scalarArgs [ε])) →
    IsWeightValues W →
    (∀ i, ContDiff ℝ 2 ((W.strainWeight i).eval W.chart)) →
    (∀ i, ContDiff ℝ 2 ((W.vorticityWeight i).eval W.chart)) →
    ContinuumConditionsGiven d (Reduction.instanceData s w.val) ∧ IsBoxUniform d ∧
      ∃ F : GivenShape.BoundValuesEntry d, GivenShape.IsBoundValuesEntry d F := by
  intro d V W A pieces lengthPass valid smoothD smoothZ
  have hLength := coverLength_eq_of_check s project tables a.length parent w.val table
    hProject hTables lengthPass
  have checks := coverChecks_of_pass s p reps w D count B layout project tables a parent table
    hProject hTables pass pieces hLength valid.chart_valid.L0_pos
  exact continuum_of_packed_cover_checked_labels s p reps w D count B N read layout parent ts labels
    A checks valid smoothD smoothZ

end
end AlpogeBuckmaster.Translation.CoefficientEnclosure
