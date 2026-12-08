import Translation.ModeCoverNativeChecks
import Translation.CoefficientCoverPoints
import Translation.CoefficientEnclosureWeightDerivatives
import Translation.WeightEnclosureReductionSamples

namespace AlpogeBuckmaster.Translation.ModeCoverNative

open NumericalCertificates RealNode ComplexNode InstanceData
open Breakdown Breakdown.CertCell Breakdown.CertCell.TailBand Breakdown.CertCell.Instance Breakdown.CellLayerSystem
open Breakdown.CellCert.GivenFields
open ModeCover ModeCoverLabels CoefficientEnclosure
open WeightEnclosure WeightEnclosure.Cumulative
open scoped ContDiff
noncomputable section

variable {s : Reduction.Layout n width c e m} {a : Sources s P} {cover : ModeCoverLabels.Layout e m}

set_option maxHeartbeats 1000000 in
def packedLowerSamples (L : ChecksLayout s a cover tableWidth) (w : Tensor P)
    (v : (Reduction.certificate s).witness) (hParent : v.val = a.data w)
    (reps : Finset ModeCoverLabels.Label) (D : CellLayerData (Parameters s) (Fin c) e m)
    (count : D.mesh.count = n) (B : ReductionEntries (Parameters s))
    (cls : cover.Bucket → Fin c) (row : CoverRow n cover) (Z : Set Plane)
    (admit : ∀ p ∈ Z, ∀ ε > 0, (L.guard row).Mem w (FarField.planeTests ε p))
    (hL : (decodeWeights s.weights.weights (Reduction.weightData s v.val)).chart.L0 =
      ExteriorCoverData.realAt (L.tableValue w) L.table.length)
    (hPos : 0 < (decodeWeights s.weights.weights (Reduction.weightData s v.val)).chart.L0)
    (valid : IsWeightValues (decodeWeights s.weights.weights (Reduction.weightData s v.val)))
    (smoothD : ∀ p ∈ Z, let f := decodeWeights s.weights.weights (Reduction.weightData s v.val)
      ContDiffAt ℝ 2 ((f.strainWeight (cls row.bucket)).eval f.chart) (planePoint p))
    (smoothZ : ∀ p ∈ Z, let f := decodeWeights s.weights.weights (Reduction.weightData s v.val)
      ContDiffAt ℝ 2 ((f.vorticityWeight (cls row.bucket)).eval f.chart) (planePoint p))
    (speed : let d := Reduction.decodedData s v.val reps D count B
      let X := Reduction.paperInstance s v.val
      let V := withWeightBounds s.weights.weights s.weights.bounds (Reduction.weightData s v.val) d X.epsFrame X.muFrame
      ∀ q : Parameter V, ∀ p ∈ Z,
        (∀ i, 0 ≤ ((V.pieces q).epsP i).speed (planePoint p)) ∧
        (∀ i, 0 ≤ ((V.pieces q).muP i).speed (planePoint p))) :
    let d := Reduction.decodedData s v.val reps D count B
    let X := Reduction.paperInstance s v.val
    let chart := (decodeWeights s.weights.weights (Reduction.weightData s v.val)).chart
    let V := withWeightBounds s.weights.weights s.weights.bounds (Reduction.weightData s v.val) d X.epsFrame X.muFrame
    let b := row.bucket
    let pieces := cover.pieceBounds b (cls b) ((row.piece L.table).decode (L.tableValue w) chart)
    LowerSamples w V Z pieces (L.coefficients cls row) (L.guard row) := by
  intro d X chart V b pieces
  have chooseSeed (q : Parameter V) := exists_seed s v reps D count B q.val q.property
  let seed (q : Parameter V) := (chooseSeed q).choose
  have seed_eq (q : Parameter V) : enclosureParameter (shiftLayout s) (shiftData s v.val) (seed q) = q.val :=
    (chooseSeed q).choose_spec
  let sample (q : Parameter V) (p : Plane) :=
    packedLowPointCoefficients s.weights.weights s.weights.bounds (Reduction.weightData s v.val)
      d X.epsFrame X.muFrame q pieces p
  refine ⟨seed,sample,?_,?_,admit⟩
  · intro q p hp ε he
    have hProject : a.reduction.eval (.cons w .nil) = .cons v.val .nil := by
      rw [hParent]
      exact CellCalculusRecord.projection_tuple a.reduction w
    have hTables : L.tableData.eval (.cons w .nil) = .cons (L.tableValue w) .nil :=
      CellCalculusRecord.projection_tuple L.tableData w
    have h := packedSetCoefficientMap_eval s a.reduction L.tableData cover b (cls b)
      L.table.length (row.piece L.table) w v.val (L.tableValue w) reps D count B (seed q) ε p
      hProject hTables hL hPos
    simp only [seed_eq] at h
    unfold ChecksLayout.coefficients
    rw [TensorMap.pipeMaps_eval]
    change withZeroCross.eval ((packedSetCoefficientMap s a.reduction L.tableData cover b (cls b)
      L.table.length (row.piece L.table)).eval (coverEnv w (seed q) ε p)) = _
    rw [h,withZeroCross_eval]
    rfl
  · intro q p hp
    exact ⟨packedLowPointCoefficients_lower s.weights.weights s.weights.bounds (Reduction.weightData s v.val)
      d X.epsFrame X.muFrame q pieces p valid (smoothD p hp) (smoothZ p hp) (speed q p hp).1 (speed q p hp).2, rfl⟩

end
end AlpogeBuckmaster.Translation.ModeCoverNative
