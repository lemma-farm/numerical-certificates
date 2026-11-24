import UpstreamFourierCheck
import Breakdown.CertCell.InstanceSmooth
import Translation.WeightEnclosureReductionChecked
import Translation.CellReductionNativeContinuum
import Translation.InstanceDataReductionNativeInputs

namespace AlpogeBuckmaster.Translation.CellReduction

open NumericalCertificates RealNode ComplexNode InstanceData ModeCoverNative CoefficientEnclosure
open Breakdown Breakdown.CertCell Breakdown.CertCell.Instance Breakdown.CellLayerSystem
open Breakdown.CertCell.GivenShape FourierReference
open InstanceData.Reduction (Layout parameters)
open WeightEnclosure WeightEnclosure.Cumulative
open scoped ContDiff
noncomputable section

attribute [local irreducible] withContinuum withEnclosure Region.Mem

private theorem weightValues_of_cumulative (s : Layout n width c e m)
    (reps : Finset ModeCoverLabels.Label) (u : (Cumulative.certificate s (sharedPrograms s) reps).witness) :
    IsWeightValues (decodeWeights s.weights.weights (Reduction.weightData s u.val)) := by
  let base := Cumulative.baseWitness s (sharedPrograms s) u
  let model := Reduction.modelWitness s base
  let full := InstanceData.ModelLink.instanceWitness (Reduction.modelLayout s) s.weights s.forms
    (Reduction.modes s) (Reduction.modelPins s) model
  exact WeightEnclosure.isWeightValues s.weights.weights s.forms
    (InstanceData.fullShapeWitness (Reduction.rowLayout s) s.weights s.forms
      (Reduction.modes s) (Reduction.modelPins s) full)

set_option maxHeartbeats 1100000 in
private theorem continuum_of_nativeRows
    (s : Layout n width c e m) (src : Reduction.Native.Sources s P)
    (cover : ModeCoverLabels.Layout e m) (L : ChecksLayout s src cover tableWidth)
    (reps : Finset ModeCoverLabels.Label) (k : SecantLayout)
    (v : (withSecantCertificate s (sharedPrograms s) reps k).witness)
    (w : (L.coverCertificate reps).witness) (hParent : v.val = src.data w.val)
    (B : ReductionEntries (Parameters s)) (N : CoerciveNumbers) :
    let d := Reduction.Native.replayData s src w.val reps B
    (ContinuumConditionsGiven d (Reduction.instanceData s (src.data w.val)) ∧ IsBoxUniform d ∧
      ∃ F : GivenShape.BoundValuesEntry d, GivenShape.IsBoundValuesEntry d F) ∧
      CoefficientConditions d (L.nativeCoefficientEntry reps w.val B) := by
  intro d
  let u := enclosureWitnessOfSecants s (sharedPrograms s) reps k v
  have hSource : u.val = src.data w.val := hParent
  let D := Reduction.Native.decodedData s src w.val reps B.offset
  let count := Reduction.Native.mesh_count s src w.val reps B.offset
  let d₀ := Reduction.decodedData s u.val reps D count B
  have hd : d₀ = d := by
    change Reduction.decodedData s u.val reps D count B =
      Reduction.decodedData s (src.data w.val) reps D count B
    rw [hSource]
  have hProject : src.reduction.eval (.cons w.val .nil) = .cons u.val .nil := by
    rw [hSource]
    exact CellCalculusRecord.projection_tuple src.reduction w.val
  let table := PotentialEntry.read L.tableData w.val
  have hTable : L.tableData.eval (.cons w.val .nil) = .cons table .nil :=
    CellCalculusRecord.projection_tuple L.tableData w.val
  have presented := presentsEnclosure_of_witness witness_exactModes witness_differentiableKeys
    ProfileField.agreesWithPaper_of_witness witness_velocitySymmetries s reps k v D count B N
  let raw := Reduction.weightData s u.val
  let W := decodeWeights s.weights.weights raw
  have valid : IsWeightValues W := weightValues_of_cumulative s reps u
  have smoothD (i : Fin c) : ContDiff ℝ 2 ((W.strainWeight i).eval W.chart) :=
    scalarSmoothOfJoins W.chart (W.strainWeight i) W.centralRadius valid.chart_valid
      (valid.strain_joined i) (valid.strain_core i) (valid.strain_decay i)
  have smoothZ (i : Fin c) : ContDiff ℝ 2 ((W.vorticityWeight i).eval W.chart) :=
    scalarSmoothOfJoins W.chart (W.vorticityWeight i) W.centralRadius valid.chart_valid
      (valid.vorticity_joined i) (valid.vorticity_core i) (valid.vorticity_decay i)
  let V := reductionCoverModel s u.val reps D count B
  let cls := LabelAlignment.classes s.weights.weights cover
  let hc : V.mesh.count = n := reductionCoverCount s u.val reps D count B
  let A := (L.table.reindex hc).decode (D := V) table W.chart
  let X := Reduction.paperInstance s u.val
  have pieces := L.localPieces_of_cover (sharedPrograms s) reps u D count B w hSource
  have hLength := coverLength_eq_of_check s src.reduction L.tableData L.table.length w.val
    u.val table hProject hTable (L.length_of_cover reps w)
  let checks : CoverChecks w.val V cover cls A
      (CoverSamples.packed s.weights.weights s.weights.bounds raw d₀ X.epsFrame X.muFrame cover cls A) :=
    coverChecks_of_pass s (sharedPrograms s) reps u D count B cover src.reduction
      L.tableData L.table w.val table hProject hTable (L.coverPass reps w) pieces
      hLength valid.chart_valid.L0_pos
  have labels := L.labels_of_cover reps w
  have links := withWeightBounds_labelLinks s (sharedPrograms s) reps u D count B cover w.val .nil labels
  let nums := ReductionAdjoint.numbers s.base (Reduction.root s u.val) N
  have same : V = d₀ := weightBoundsRetained s (sharedPrograms s) reps u D count B
  have enclosed : ∀ q ∈ V.cert.params, InstanceSplit.EnclosureAdmissibleClauses
      (V.pieces q) (V.cert.period q) (V.bounds q) V.given V.givenHess
      nums.epsSup nums.epsGradSup nums.ratio := by
    rw [same]
    exact enclosure_of_reduction s (sharedPrograms s) reps u D count N B presented
  have coefV : CoefficientConditions V (A.decode cls) :=
    CoverChecks.packed_sound s.weights.weights s.weights.bounds raw d₀ X.epsFrame X.muFrame
      cover cls A checks links valid smoothD smoothZ ⟨_,_,_,enclosed⟩
  have coef : CoefficientConditions d₀ (A.decode cls) := same ▸ coefV
  have cont : ContinuumConditionsGiven d₀ (Reduction.instanceData s u.val) :=
    continuum_of_reduction s (sharedPrograms s) reps u D count N B presented ⟨_,coef⟩
  have boxes : IsBoxUniform d₀ ∧ ∃ F : GivenShape.BoundValuesEntry d₀, GivenShape.IsBoundValuesEntry d₀ F :=
    boxUniform_boundValues s (sharedPrograms s) reps u D count B
  rw [hd] at cont boxes coef
  rw [hSource] at cont
  have entryEq : A.decode cls = L.nativeCoefficientEntry reps w.val B := by
    unfold ChecksLayout.nativeCoefficientEntry ChecksLayout.nativeCoverData
    change A.decode cls = ((L.table.reindex _).decode (D := d) table
      (decodeWeights s.weights.weights (Reduction.weightData s (src.data w.val))).chart).decode cls
    have chartEq : W.chart =
        (decodeWeights s.weights.weights (Reduction.weightData s (src.data w.val))).chart :=
      congrArg (fun f => (decodeWeights s.weights.weights (Reduction.weightData s f)).chart) hSource
    rw [← chartEq]
    exact coverEntry_model_congr L.table table W.chart (same.trans hd) hc _ cls
  exact ⟨⟨cont, boxes⟩, entryEq ▸ coef⟩

set_option maxHeartbeats 1000000 in
/-- The native certificate supplies the continuum, box and coefficient
bounds on the replayed layer from the same tensor. -/
theorem native_continuum_of_witness
    (s : Layout n width c e m) (extra : ℕ) (a : Programs (Data s extra) n (parameters s))
    (reps : Finset ModeCoverLabels.Label) (k : SecantTable s.weights.bounds.labels)
    (src : InstanceData.Reduction.Native.Sources s (Data s extra))
    (cover : ModeCoverLabels.Layout e m)
    (L : ChecksLayout s (nativeSources s extra src) cover tableWidth) (shells : ℕ)
    (offset : TensorMap [Data s extra] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])
    (globalError : TensorMap [Data s extra] [R0])
    (w : (withContinuum s extra a reps k L).witness) :
    let source := nativeSources s extra src
    let u := source.data w.val
    let B := Reduction.Native.entries s source shells offset w.val
    let d := Reduction.Native.replayData s source w.val reps B
    (ContinuumConditionsGiven d (Reduction.instanceData s u) ∧ IsBoxUniform d ∧
      ∃ F : GivenShape.BoundValuesEntry d, GivenShape.IsBoundValuesEntry d F) ∧
      CoefficientConditions d (L.nativeCoefficientEntry reps w.val B) := by
  intro source raw B d
  let v := enclosureOfCells s extra a reps k (enclosureOfContinuum s extra a reps k L w)
  let tests := coverOfContinuum s extra a reps k L w
  let N := ReductionNumbers.decode s.base (Reduction.root s raw) globalError w.val
  have project : v.val = source.data tests.val := rfl
  exact continuum_of_nativeRows s source cover L reps k.layout v tests project B N

set_option maxHeartbeats 1600000 in
/-- The continuum conditions concern the dependent layer and instance
selected by the native input decoder. -/
theorem nativeInputs_continuum_of_witness
    (s : Layout n width c e m) (extra : ℕ) (a : Programs (Data s extra) n (parameters s))
    (src : InstanceData.Reduction.Native.Sources s (Data s extra))
    (I : Reduction.Native.InputLayout s (nativeSources s extra src))
    (cover : ModeCoverLabels.Layout e m)
    (L : ChecksLayout s (nativeSources s extra src) cover tableWidth)
    (k : SecantTable s.weights.bounds.labels)
    (w : (withContinuum s extra a I.reps k L).witness) :
    let out := I.inputs s (nativeSources s extra src) w.val
    ContinuumConditionsGiven out.D out.X ∧ IsBoxUniform out.D ∧
      ∃ F : GivenShape.BoundValuesEntry out.D, GivenShape.IsBoundValuesEntry out.D F := by
  dsimp only
  rw [I.layer_eq s (nativeSources s extra src) w.val]
  exact (native_continuum_of_witness s extra a I.reps k src cover L I.shells I.offset I.globalError w).1

/-- info: 'AlpogeBuckmaster.Translation.CellReduction.native_continuum_of_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_continuum_of_witness

/-- info: 'AlpogeBuckmaster.Translation.CellReduction.nativeInputs_continuum_of_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nativeInputs_continuum_of_witness

end
end AlpogeBuckmaster.Translation.CellReduction
