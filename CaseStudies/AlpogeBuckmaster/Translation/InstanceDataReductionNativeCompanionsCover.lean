import Translation.InstanceDataReductionNativeCompanionsProgram
import Translation.InstanceDataReductionNativeCompanionsFar
import Translation.InstanceDataReductionNativeInputsChecks
import Translation.ModeCoverNativeOffMode
import Translation.ModeCoverReductionFamilies
import Translation.CellReductionCoverLabels
import Translation.WeightEnclosureReductionChecked

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.CertCell.GivenShape Breakdown.CertCell.Instance
open Assembly ModeCover ModeCoverNative CoefficientEnclosure
open WeightEnclosure WeightEnclosure.Cumulative FourierReference
open scoped ContDiff
noncomputable section

/-- Analytic replay for the exact reference and joined scalar profiles.
All numerical premises are carried separately by the joined certificate. -/
structure CoverReplay (c e m : ℕ) : Prop where
  regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model
  agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
    (x : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs x.val
  hessian : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
    (x : (ProfileField.certificate c rs).witness),
      let P := ProfileField.shapeParams c rs x.val
      let J := (ProfileField.givenJets c rs x.val).model
      VelocityFormula P J ∧ ConjugateKeys P J ∧ FlipKeys P J ∧
        ExactModes P J ∧ HessianWaves P J ∧ DifferentiableKeys P J
  smooth : ∀ (W : WeightValues (Fin c) e m), IsWeightValues W →
    (∀ i, ContDiff ℝ 2 ((W.strainWeight i).eval W.chart)) ∧
    (∀ i, ContDiff ℝ 2 ((W.vorticityWeight i).eval W.chart))

structure CoverConditionsGiven (I : AlpogeBuckmaster.Inputs) : Prop where
  offModes : Assembly.IsOffModeCover I.D I.R I.Y.offModes
  exterior : Assembly.IsExteriorCover I.D I.Y.exterior
  stretch : Real.sqrt (7/2) ≤ I.Y.exterior.charges.stretchConst
  farField : FarFieldConditions I.D I.Y.farField

variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
  (f : FarFieldView s a) (k : SecantLayout)

private theorem tested_of_mode (L : ModeCoverLabels.Layout e m) (K : Fin n)
    (ι : Label) (hi : ι ∉ ((rowLayout s).rowShift.rows.mesh.cells K).resolved) :
    offModeTested s L K (L.classify ι) = true := by
  unfold ModeCoverLabels.Layout.classify
  split
  · simp [offModeTested,hi]
  · rfl

attribute [local irreducible] Region.Mem Reduction.certificate withSecantCertificate sharedPrograms
  withNativeCoverChecks withFarFieldChecks withChargeChecks
  ModeCoverNative.decodeOff ModeCoverNative.decodeExterior

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4000 in
/-- Replay the original off-mode, exterior and far-field predicates for the
covers installed by the native input layout. -/
theorem InputLayout.covers_of_witness (H : CoverReplay c e m)
    (w : (withNativeCoverChecks s a v f).witness)
    (parentPasses :
      (let E := withSecantCertificate s (sharedPrograms s) v.reps k;
        IncludedAt (a.data w.val) E.premise E.conclusion) ∧
      (let B := (v.coverChecks s a).coverCertificate v.reps;
        IncludedAt w.val B.premise B.conclusion))
    (parentMesh : IsCellMesh (v.inputs s a w.val).D.mesh) :
    CoverConditionsGiven (v.inputs s a w.val) := by
  let x := w.val
  let F := beforeNativeCoverChecks s a v f w
  let G := beforeFarFieldChecks s a f F
  let p := sharedPrograms s
  let E : (withSecantCertificate s p v.reps k).witness := ⟨a.data x, parentPasses.1⟩
  let u := enclosureWitnessOfSecants s p v.reps k E
  let L := v.coverChecks s a
  let bw : (L.coverCertificate v.reps).witness := ⟨x, parentPasses.2⟩
  let cls := coverClasses s a v
  let B := entries s a v.shells v.offset x
  let N := ReductionNumbers.decode s.base (root s (a.data x)) v.globalError x
  let seed := decodedData s a x v.reps B.offset
  let count := mesh_count s a x v.reps B.offset
  let D := replayData s a x v.reps B
  let l := a.cells.forReduction s a.reduction
  let same := cellMesh s a x v.reps B
  let Q := l.withCharges x D same
  have q_eq : Q = D := withCharges_eq s a x v.reps B
  have countD : D.mesh.count = n := (congrArg CellMesh.count same).symm
  have countQ : Q.mesh.count = n :=
    (congrArg CellMesh.count (congrArg CellLayerData.mesh q_eq)).trans countD
  let W := decodeWeights s.weights.weights (Reduction.weightData s (a.data x))
  let chart := W.chart
  let V := reductionCoverModel s u.val v.reps seed count B
  have val : u.val = a.data x := rfl
  have valE : E.val = u.val := rfl
  have hProject : a.reduction.eval (.cons x .nil) = .cons u.val .nil := by
    rw [val]
    exact CellCalculusRecord.projection_tuple a.reduction x
  have hTable : L.tableData.eval (.cons x .nil) = .cons (L.tableValue x) .nil :=
    CellCalculusRecord.projection_tuple L.tableData x
  have hL : chart.L0 = ExteriorCoverData.realAt (L.tableValue x) L.table.length :=
    coverLength_eq_of_check s a.reduction L.tableData L.table.length x u.val (L.tableValue x)
      hProject hTable (L.length_of_cover v.reps bw)
  have v_eq : V = D := weightBoundsRetained s p v.reps u seed count B
  have vq : V = Q := v_eq.trans q_eq.symm
  have wall : CellMesh.decodeMesh (rowLayout s).rowShift.rows.mesh
      (ModeCoverData.wallsAt (a.reduction.pipeMaps (Reduction.wallInput s)) x) = Q.mesh :=
    (reductionCoverMesh s u.val v.reps seed count B x a.reduction hProject).symm.trans
      (congrArg CellLayerData.mesh vq)
  have links : LabelLinks Q v.cover.labels cls := by
    rw [q_eq]
    exact labelLinks_of_reduction s p v.reps u seed count B v.cover.labels x .nil (L.labels_of_cover v.reps bw)
  have piece (row : CoverRow n v.cover.labels) (Z : Set Plane)
      (admit : ∀ y ∈ Z, ∀ ε > 0, (L.guard row).Mem x (FarField.planeTests ε y)) :
      LocalPieces x Q v.cover.labels row.bucket Z ((row.piece L.table).decode (L.tableValue x) chart) := by
    rw [← vq]
    exact packedLocalPieces L p v.reps u x val seed count B row Z admit hL (L.piecePass v.reps bw row)
  have weightsAt : decodeWeights s.weights.weights (Reduction.weightData s u.val) = W :=
    congrArg (fun data => decodeWeights s.weights.weights (Reduction.weightData s data)) val
  have valid : IsWeightValues W :=
    (congrArg IsWeightValues weightsAt).mp (validWeights s (baseWitness s p u))
  have smooth := H.smooth W valid
  have read : PresentsEnclosure p u.val (Reduction.decodedData s u.val v.reps seed count B)
      (ReductionAdjoint.numbers s.base (root s u.val) N) := by
    rw [←valE]
    exact presentsEnclosure_of_witness
      (fun c rs x => (H.hessian c rs x).2.2.2.1)
      (fun c rs x => (H.hessian c rs x).2.2.2.2.2) H.agree
      (fun c rs x => let h := H.hessian c rs x; ⟨h.1,h.2.1,h.2.2.1⟩)
      s v.reps k E seed count B N
  have samples (row : CoverRow n v.cover.labels) (Z : Set Plane)
      (admit : ∀ y ∈ Z, ∀ ε > 0, (L.guard row).Mem x (FarField.planeTests ε y)) :
      LowerSamples x Q Z (v.cover.labels.pieceBounds row.bucket (cls row.bucket)
        ((row.piece L.table).decode (L.tableValue x) chart)) (L.coefficients cls row) (L.guard row) := by
    rw [←vq]
    exact packedLowerSamples_of_enclosure L p v.reps u x val seed count B N read cls row Z admit hL
      smooth.1 smooth.2
  have mesh : IsCellMesh D.mesh := parentMesh
  have ccheck := (l.chargeChecks_of_pass x (chargePass_of_chargeWitness s a G)).1
  have passOff (K : Fin D.mesh.count) (b : v.cover.labels.Bucket)
      (active : ∃ ι ∉ D.mesh.resolved K, v.cover.labels.classify ι = b) :
      ChargedCoverReplay.Passes (L.cellCertificate cls (K.cast countD) b) x := by
    obtain ⟨ι,hi,rfl⟩ := active
    have wallD := (congrArg CellLayerData.mesh q_eq).symm.trans wall.symm
    rw [decodedMesh_resolved_cast D.mesh (rowLayout s).rowShift.rows.mesh _ countD wallD K] at hi
    exact offModePass_of_coverWitness s a v w (K.cast countD) _
      (tested_of_mode s v.cover.labels _ ι hi)
  have offPieces (K : Fin Q.mesh.count) (b : v.cover.labels.Bucket) :
      LocalPieces x Q v.cover.labels b (offRegion Q K)
        ((L.table.cell (K.cast countQ) b).decode (L.tableValue x) chart) :=
    piece (.cell (K.cast countQ) b) (offRegion Q K) (L.cellAdmits x Q countQ wall K b)
  have offSamples (K : Fin Q.mesh.count) (b : v.cover.labels.Bucket) :
      let J := K.cast countQ
      LowerSamples x Q (offRegion Q K)
        (v.cover.labels.pieceBounds b (cls b) ((L.table.cell J b).decode (L.tableValue x) chart))
        (L.coefficients cls (.cell J b)) (L.guard (.cell J b)) :=
    samples (.cell (K.cast countQ) b) (offRegion Q K) (L.cellAdmits x Q countQ wall K b)
  have names := namedCharges_of_coverWitness s a v w
  have off := offMode_of_passes (s := s) (a := a) (cover := v.cover.labels) L x D chart
    same countQ mesh cls links hL names ccheck (fun K b _ => offPieces K b) (fun K b _ => offSamples K b) passOff
  have far := InputLayout.farField_of_witness H.agree
    (fun c rs x => let h := H.hessian c rs x; ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩) s a v f F
  have checkedFar : FarFieldConditions Q
      (FarField.decode a.exterior (PotentialEntry.read a.exteriorData x)) := far.1
  have farMesh : FarField.meshOf a.exterior (PotentialEntry.read a.exteriorData x) = Q.mesh := far.2
  have ext := exterior_of_passes L x Q chart cls links wall farMesh rfl checkedFar hL
    (square_of_coverWitness s a v w)
    (fun b => piece (.far b) (rayRegion (L.farEntry x chart b)) (L.rayAdmits x b chart))
    (fun b => piece (.compact b) (compactRegion (L.farEntry x chart b) Q) (L.compactAdmits x Q wall b chart))
    (fun b => samples (.far b) (rayRegion (L.farEntry x chart b)) (L.rayAdmits x b chart))
    (fun b => samples (.compact b) (compactRegion (L.farEntry x chart b) Q) (L.compactAdmits x Q wall b chart))
    (exteriorPass_of_coverWitness s a v w)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [InputLayout.inputs, AssemblyCellBlocks.Packed.CoverViews.rawEntries]
    exact off
  · simp only [InputLayout.inputs, AssemblyCellBlocks.Packed.CoverViews.rawEntries]
    exact ext.1
  · simp only [InputLayout.inputs, AssemblyCellBlocks.Packed.CoverViews.rawEntries]
    exact ext.2
  · simp only [InputLayout.inputs, AssemblyCellBlocks.Packed.CoverViews.rawEntries]
    exact checkedFar

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
