import Certificate.CoefficientEnclosureHarmonics
import Translation.CoefficientEnclosureWeights
import Translation.WeightDerivativeShare

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell
open Breakdown.CellCert.GivenFields (ChartParams)
open Breakdown.CertCell.TailBand
open WeightEnclosure (BoundLayout HarmonicLayout ChartBoundLayout chartBoundInput_eval
  decodeAmplitude decodeChartBound)
open ModeCoverLabels (inwardWeight outwardWeight signedMember)
open private harmonicConst harmonicScale harmonicTerm memberMap from Certificate.CoefficientEnclosureHarmonics
open private sumShareMaps from Certificate.WeightDerivativeShare
open private readScalar scalar_output sumShareMaps_eval from Translation.WeightDerivativeShare
open private inward_weighted outward_weighted from Translation.ModeCoverLabels
open private amplitudeSample amplitudeSample_eq from Translation.CoefficientEnclosureWeights
noncomputable section

def harmonicQuery (w : Tensor (CVec width)) (y : Space) : Tuple Tensor (HarmonicQuery width) :=
  .cons w (.cons (fun u => y (u 0)) .nil)

private theorem harmonicConst_eval (n : ℕ) (env : Tuple Tensor Γ) :
    (harmonicConst n).eval env = .cons (fun _ => (n : ℝ)) .nil := by
  change Tuple.cons (F := Tensor) (a := R0) (fun _ => ((n : ℤ) : ℝ)) .nil = _
  simp

private theorem harmonicScale_eval (n : ℕ) (a : ℝ) :
    (harmonicScale n).eval (.cons (fun _ => a) .nil) =
      .cons (fun _ => (n : ℝ)*a) .nil := by
  change Tuple.cons (F := Tensor) (a := R0) (fun _ =>
    ∑ _ : Coord [], ((n : ℤ) : ℝ)*a) .nil = _
  simp [Coord]

private theorem harmonicTerm_eval (length : Fin width) (bounds : BoundLayout width e m)
    (pick : HarmonicLayout width → ChartBoundLayout width) (weight : WeightEnclosure.Label → ℕ)
    (β : WeightEnclosure.Label) (hβ : β ∈ bounds.labels)
    (w : Tensor (CVec width)) (y : Space) (P : ChartParams) (hL : P.L0 = (w (vecCoord length)).re) :
    readScalar ((harmonicTerm length bounds pick weight β).eval (harmonicQuery w y)) =
      (weight β : ℝ) * amplitudeSample length bounds w P pick β y := by
  unfold harmonicTerm amplitudeSample
  cases h : bounds.harmonics.find? (fun row => row.label == β) with
  | none =>
    obtain ⟨row,hr,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hβ)
    have no := List.find?_eq_none.mp h row hr
    simp [he] at no
  | some row =>
    unfold harmonicQuery
    rw [TensorMap.pipeMaps_eval,chartBoundInput_eval length _ w y P hL,harmonicScale_eval]
    change (weight β : ℝ) * (decodeChartBound (pick row) w).eval P y =
      (weight β : ℝ) * chartSample length (pick row) w y
    rw [chartSample_eq length _ w P hL y]

theorem paddedHarmonicMap_eval (length : Fin width) (bounds : BoundLayout width e m)
    (pick : HarmonicLayout width → ChartBoundLayout width) (β : WeightEnclosure.Label)
    (w : Tensor (CVec width)) (y : Space) (P : ChartParams) (hL : P.L0 = (w (vecCoord length)).re) :
    (paddedHarmonicMap length bounds pick β).eval (harmonicQuery w y) =
      .cons (fun _ => if β ∈ bounds.labels then (decodeAmplitude bounds w pick β).eval P y else 0) .nil := by
  by_cases present : β ∈ bounds.labels
  · rw [paddedHarmonicMap,
      scalar_output ((harmonicTerm length bounds pick (fun _ => 1) β).eval (harmonicQuery w y)),
      harmonicTerm_eval length bounds pick _ β present w y P hL,
      amplitudeSample_eq length bounds w P hL pick β y]
    simp [present]
  · have absent : bounds.harmonics.find? (fun row => row.label == β) = none :=
      List.find?_eq_none.mpr fun row hr hit =>
        present (List.mem_toFinset.mpr (List.mem_map.mpr ⟨row,hr,by simpa using hit⟩))
    rw [paddedHarmonicMap, harmonicTerm, absent, harmonicConst_eval]
    simp [present]

private theorem harmonicContraction_eval (length : Fin width) (bounds : BoundLayout width e m)
    (pick : HarmonicLayout width → ChartBoundLayout width) (weight : WeightEnclosure.Label → ℕ)
    (w : Tensor (CVec width)) (y : Space) (P : ChartParams) (hL : P.L0 = (w (vecCoord length)).re) :
    (harmonicContraction length bounds pick weight).eval (harmonicQuery w y) =
      .cons (fun _ => ∑ β ∈ bounds.labels, (weight β : ℝ) * amplitudeSample length bounds w P pick β y) .nil := by
  let labels := (bounds.harmonics.map HarmonicLayout.label).dedup
  let f (β : WeightEnclosure.Label) := (weight β : ℝ) * amplitudeSample length bounds w P pick β y
  change (sumShareMaps (labels.map (harmonicTerm length bounds pick weight))).eval (harmonicQuery w y) = _
  rw [sumShareMaps_eval,List.map_map]
  simp only [Function.comp_def]
  have same : (labels.map (fun β =>
      readScalar ((harmonicTerm length bounds pick weight β).eval (harmonicQuery w y)))) = labels.map f := by
    apply List.map_congr_left
    intro β hβ
    have mem : β ∈ bounds.labels := by simpa [labels, BoundLayout.labels] using hβ
    exact harmonicTerm_eval length bounds pick weight β mem w y P hL
  rw [same, ← List.sum_toFinset f (List.nodup_dedup _)]
  have support : labels.toFinset = bounds.labels := by
    ext β
    simp [labels,BoundLayout.labels]
  rw [support]

private theorem inwardMap_eval (length : Fin width) (bounds : BoundLayout width e m)
    (pick : HarmonicLayout width → ChartBoundLayout width) (modes : Finset WeightEnclosure.Label)
    (ξ : WeightEnclosure.Label) (w : Tensor (CVec width)) (y : Space) (P : ChartParams)
    (hL : P.L0 = (w (vecCoord length)).re) :
    (harmonicContraction length bounds pick (inwardWeight modes ξ)).eval (harmonicQuery w y) =
      .cons (fun _ => PieceWeights.inward (sampledBounds length bounds w P)
        (↑modes : Set WeightEnclosure.Label) (amplitudeSample length bounds w P pick) ξ y) .nil := by
  rw [harmonicContraction_eval length bounds pick _ w y P hL,
    inward_weighted (sampledBounds length bounds w P) modes]
  rfl

private theorem outwardMap_eval (length : Fin width) (bounds : BoundLayout width e m)
    (pick : HarmonicLayout width → ChartBoundLayout width) (modes : Finset WeightEnclosure.Label)
    (ξ : WeightEnclosure.Label) (w : Tensor (CVec width)) (y : Space) (P : ChartParams)
    (hL : P.L0 = (w (vecCoord length)).re) :
    (harmonicContraction length bounds pick (outwardWeight modes ξ)).eval (harmonicQuery w y) =
      .cons (fun _ => PieceWeights.outward (sampledBounds length bounds w P)
        (↑modes : Set WeightEnclosure.Label) (amplitudeSample length bounds w P pick) ξ y) .nil := by
  rw [harmonicContraction_eval length bounds pick _ w y P hL,
    outward_weighted (sampledBounds length bounds w P) modes]
  rfl

theorem harmonicSumMap_eval (length : Fin width) (bounds : BoundLayout width e m)
    (w : Tensor (CVec width)) (y : Space) (P : ChartParams) (hL : P.L0 = (w (vecCoord length)).re) :
    (harmonicSumMap length bounds).eval (harmonicQuery w y) =
      .cons (fun _ => PieceWeights.harmonicSum (sampledBounds length bounds w P) y) .nil := by
  rw [harmonicSumMap,harmonicContraction_eval length bounds _ _ w y P hL]
  simp [PieceWeights.harmonicSum,sampledBounds]

private theorem memberMap_eval (modes : Finset WeightEnclosure.Label) (ξ : WeightEnclosure.Label)
    (w : Tensor (CVec width)) (y : Space) :
    (memberMap modes ξ).eval (harmonicQuery w y) =
      .cons (fun _ => ModeWeights.ind (PieceWeights.inPiece (↑modes : Set WeightEnclosure.Label) ξ))
        .nil := by
  rw [memberMap,harmonicConst_eval]
  simp [signedMember,ModeWeights.ind,PieceWeights.inPiece]

theorem epsHarmonicMap_eval (s : WeightEnclosure.Layout width c e m)
    (bounds : BoundLayout width e m) (ξ : WeightEnclosure.Label) (i : Fin e)
    (w : Tensor (CVec width)) (y : Space) (P : ChartParams) (hL : P.L0 = (w (vecCoord s.length)).re) :
    let H := sampledBounds s.length bounds w P
    let modes : Set WeightEnclosure.Label := ↑(s.eps i).modes
    let inward (j : Fin 4) := PieceWeights.inward H modes (ampOf H j) ξ y
    let outward (j : Fin 4) := PieceWeights.outward H modes (ampOf H j) ξ y
    (epsHarmonicMap s bounds ξ i).eval (harmonicQuery w y) =
      .cons (fun _ => ModeWeights.ind (PieceWeights.inPiece modes ξ))
        (.cons (fun _ => inward 0) (.cons (fun _ => inward 1) (.cons (fun _ => inward 2)
          (.cons (fun _ => inward 3) (.cons (fun _ => outward 0) (.cons (fun _ => outward 1)
            (.cons (fun _ => outward 2) (.cons (fun _ => outward 3) .nil)))))))) := by
  intro H modes inward outward
  unfold epsHarmonicMap
  simp only [TensorMap.pairMaps_eval, memberMap_eval,
    inwardMap_eval s.length bounds _ _ ξ w y P hL,
    outwardMap_eval s.length bounds _ _ ξ w y P hL]
  rfl

theorem muHarmonicMap_eval (s : WeightEnclosure.Layout width c e m)
    (bounds : BoundLayout width e m) (ξ : WeightEnclosure.Label) (i : Fin m)
    (w : Tensor (CVec width)) (y : Space) (P : ChartParams) (hL : P.L0 = (w (vecCoord s.length)).re) :
    let H := sampledBounds s.length bounds w P
    let modes : Set WeightEnclosure.Label := ↑(s.mu i).modes
    (muHarmonicMap s bounds ξ i).eval (harmonicQuery w y) =
      .cons (fun _ => ModeWeights.ind (PieceWeights.inPiece modes ξ))
        (.cons (fun _ => PieceWeights.inward H modes H.ampW ξ y)
          (.cons (fun _ => PieceWeights.inward H modes H.ampGradW ξ y)
            (.cons (fun _ => PieceWeights.outward H modes H.ampW ξ y)
              (.cons (fun _ => PieceWeights.outward H modes H.ampGradW ξ y) .nil)))) := by
  intro H modes
  unfold muHarmonicMap
  simp only [TensorMap.pairMaps_eval, memberMap_eval,
    inwardMap_eval s.length bounds _ _ ξ w y P hL,
    outwardMap_eval s.length bounds _ _ ξ w y P hL]
  rfl

end
end AlpogeBuckmaster.Translation.CoefficientEnclosure
