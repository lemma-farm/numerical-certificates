import Translation.CellReductionCoverLabels
import Translation.CoefficientEnclosurePackedConditions

namespace AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.Instance
open Breakdown.CellLayerSystem InstanceData CoefficientEnclosure
open scoped ContDiff
noncomputable section

/-- Coefficient floors and resolved lower bounds for the same weight and speed
tables as the enclosure supply all continuum and box fields of the cell layer. -/
theorem continuum_of_packed_cover {parent : Tensor P} (s : Reduction.Layout n width c e m)
    (p : EnclosurePrograms (Reduction.Data s) (Parameters s) e m) (reps : Finset Label)
    (w : (certificate s p reps).witness) (D : CellLayerData (Parameters s) (Fin c) e m)
    (count : D.mesh.count = n) (B : ReductionEntries (Parameters s)) (N : CoerciveNumbers)
    (read : PresentsEnclosure p w.val (Reduction.decodedData s w.val reps D count B)
      (ReductionAdjoint.numbers s.base (Reduction.root s w.val) N))
    (cover : ModeCoverLabels.Layout e m) (cls : cover.Bucket → Fin c) :
    let d := Reduction.decodedData s w.val reps D count B
    let X := Reduction.paperInstance s w.val
    let raw := Reduction.weightData s w.val
    let W := decodeWeights s.weights.weights raw
    let V := withWeightBounds s.weights.weights s.weights.bounds raw d X.epsFrame X.muFrame
    ∀ A : CoverData V cover,
      CoverChecks parent V cover cls A (CoverSamples.packed s.weights.weights s.weights.bounds raw d
        X.epsFrame X.muFrame cover cls A) →
      ModeCover.LabelLinks V cover cls → IsWeightValues W →
      (∀ i, ContDiff ℝ 2 ((W.strainWeight i).eval W.chart)) →
      (∀ i, ContDiff ℝ 2 ((W.vorticityWeight i).eval W.chart)) →
      ContinuumConditionsGiven d (Reduction.instanceData s w.val) ∧ IsBoxUniform d ∧
        ∃ F : GivenShape.BoundValuesEntry d, GivenShape.IsBoundValuesEntry d F := by
  intro d X raw W V A checks links valid smoothD smoothZ
  let q := ReductionAdjoint.numbers s.base (Reduction.root s w.val) N
  have same : V = d := weightBoundsRetained s p reps w D count B
  have enclosed := enclosure_of_reduction s p reps w D count N B read
  have coefficients := CoverChecks.packed_sound s.weights.weights s.weights.bounds raw d
    X.epsFrame X.muFrame cover cls A checks links valid smoothD smoothZ
  have onV : ∀ v ∈ V.cert.params, InstanceSplit.EnclosureAdmissibleClauses
      (V.pieces v) (V.cert.period v) (V.bounds v) V.given V.givenHess q.epsSup q.epsGradSup q.ratio := by
    rw [same]
    exact enclosed
  have onD : ∃ E : CoefficientEntry (Fin c) e m, CoefficientConditions d E := by
    rw [← same]
    exact ⟨A.decode cls, coefficients ⟨_, _, _, onV⟩⟩
  exact ⟨continuum_of_reduction s p reps w D count N B read onD, boxUniform_boundValues s p reps w D count B⟩

/-- Replace the continuum replay's abstract label links with a finite check of
the native class, piece mode and harmonic dictionaries. -/
theorem continuum_of_packed_cover_checked_labels (s : Reduction.Layout n width c e m)
    (p : EnclosurePrograms (Reduction.Data s) (Parameters s) e m) (reps : Finset Label)
    (w : (certificate s p reps).witness) (D : CellLayerData (Parameters s) (Fin c) e m)
    (count : D.mesh.count = n) (B : ReductionEntries (Parameters s)) (N : CoerciveNumbers)
    (read : PresentsEnclosure p w.val (Reduction.decodedData s w.val reps D count B)
      (ReductionAdjoint.numbers s.base (Reduction.root s w.val) N))
    (cover : ModeCoverLabels.Layout e m) (x : Tensor P) (ts : Tuple Tensor T)
    (pass : (labelCheck s reps cover).Mem x ts) :
    let d := Reduction.decodedData s w.val reps D count B
    let X := Reduction.paperInstance s w.val
    let raw := Reduction.weightData s w.val
    let W := decodeWeights s.weights.weights raw
    let V := withWeightBounds s.weights.weights s.weights.bounds raw d X.epsFrame X.muFrame
    let cls := LabelAlignment.classes s.weights.weights cover
    ∀ A : CoverData V cover,
      CoverChecks x V cover cls A (CoverSamples.packed s.weights.weights s.weights.bounds raw d
        X.epsFrame X.muFrame cover cls A) →
      IsWeightValues W →
      (∀ i, ContDiff ℝ 2 ((W.strainWeight i).eval W.chart)) →
      (∀ i, ContDiff ℝ 2 ((W.vorticityWeight i).eval W.chart)) →
      ContinuumConditionsGiven d (Reduction.instanceData s w.val) ∧ IsBoxUniform d ∧
        ∃ F : GivenShape.BoundValuesEntry d, GivenShape.IsBoundValuesEntry d F := by
  intro d X raw W V cls A checks valid smoothD smoothZ
  exact continuum_of_packed_cover s p reps w D count B N read cover cls A checks
    (withWeightBounds_labelLinks s p reps w D count B cover x ts pass) valid smoothD smoothZ

end
end AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
