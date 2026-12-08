import Translation.CoefficientEnclosureDerivativeSigns
import Translation.CoefficientEnclosurePackedPoint
import Translation.WeightDerivativeOriginEvaluation
import Translation.WeightEnclosureBounds

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure
open Breakdown Breakdown.CertCell Breakdown.CertCell.Instance Breakdown.CertCell.TailBand
open NumericalCertificates ComplexNode
open WeightEnclosure (BoundLayout decodeWeights packedGradientBound packedGradientBound_sound
  packedHessianBound packedHessianBound_sound withWeightBounds)
open scoped ContDiff
noncomputable section

/-- Take every derivative sample from the original weight slots and the
paper's own physical chart. The selected convection class is shared. -/
def packedDerivativeSamples (s : WeightEnclosure.Layout width c e m)
    (w : Tensor (CVec width)) (i : Fin c) (y : Space) : DerivativeSamples e m :=
  let P := (decodeWeights s w).chart
  { eps := fun j => packedGradientBound P (s.eps j).weight w 1 y
    mu := fun j => packedGradientBound P (s.mu j).weight w 2 y
    convD := packedHessianBound P (s.strain i) w y
    convZ := packedHessianBound P (s.vorticity i) w y }

/-- The same packed gradient arithmetic supplies the epsilon gradient sum
in the admissibility clauses at any Cartesian query. -/
def packedEpsGradientSum (s : WeightEnclosure.Layout width c e m)
    (w : Tensor (CVec width)) (y : Space) : ℝ :=
  ∑ j : Fin e, packedGradientBound (decodeWeights s w).chart (s.eps j).weight w 1 y

theorem packedEpsGradientSum_sound (s : WeightEnclosure.Layout width c e m)
    (w : Tensor (CVec width)) (valid : IsWeightValues (decodeWeights s w))
    (ef : Fin e → ℝ) (mf : Fin m → ℝ) (es : Fin e → Space → ℝ) (ms : Fin m → Space → ℝ)
    (y : Space) :
    (∑ j : Fin e, PieceWeights.wtGrad (((decodeWeights s w).pieces ef mf es ms).epsP j).wt y)
      ≤ packedEpsGradientSum s w y := by
  unfold packedEpsGradientSum
  apply Finset.sum_le_sum
  intro j _
  exact packedGradientBound_sound (decodeWeights s w).chart (s.eps j).weight w 1 y
    valid.chart_valid.L0_pos (valid.eps_joined j) (valid.eps_flat j)

theorem packedDerivativeSamples_sound (s : WeightEnclosure.Layout width c e m)
    (b : BoundLayout width e m) (w : Tensor (CVec width)) (D : CellLayerData k (Fin c) e m)
    (ef : (Fin k → ℝ) → Fin e → ℝ) (mf : (Fin k → ℝ) → Fin m → ℝ)
    (q : Fin k → ℝ) (i : Fin c) (y : Space)
    (valid : IsWeightValues (decodeWeights s w))
    (smoothD : ContDiffAt ℝ 2 (((decodeWeights s w).strainWeight i).eval (decodeWeights s w).chart) y)
    (smoothZ : ContDiffAt ℝ 2 (((decodeWeights s w).vorticityWeight i).eval (decodeWeights s w).chart) y) :
    let M := ((withWeightBounds s b w D ef mf).pieces q)
    let A := packedDerivativeSamples s w i y
    (∀ j, PieceWeights.wtGrad (M.epsP j).wt y ≤ A.eps j) ∧
      (∀ j, PieceWeights.wtGrad (M.muP j).wt y ≤ A.mu j) ∧
      ModeWeights.secondDerivNorm (M.convD i) y ≤ A.convD ∧
      ModeWeights.secondDerivNorm (M.convZ i) y ≤ A.convZ := by
  let W := decodeWeights s w
  have hL : 0 < W.chart.L0 := valid.chart_valid.L0_pos
  exact ⟨fun j => packedGradientBound_sound W.chart (s.eps j).weight w 1 y hL
    (valid.eps_joined j) (valid.eps_flat j),
    fun j => packedGradientBound_sound W.chart (s.mu j).weight w 2 y hL
      (valid.mu_joined j) (valid.mu_flat j),
    packedHessianBound_sound W.chart (s.strain i) w y hL (valid.strain_joined i)
      (valid.strain_core i) smoothD,
    packedHessianBound_sound W.chart (s.vorticity i) w y hL (valid.vorticity_joined i)
      (valid.vorticity_core i) smoothZ⟩

/-- Compute the five lower coefficients from the packed scalar, speed,
harmonic, and derivative samples. -/
def packedDerivativeCoefficients (s : WeightEnclosure.Layout width c e m)
    (b : BoundLayout width e m) (w : Tensor (CVec width)) (D : CellLayerData k (Fin c) e m)
    (ef : (Fin k → ℝ) → Fin e → ℝ) (mf : (Fin k → ℝ) → Fin m → ℝ)
    (q : Fin k → ℝ) (ι : ℤ × ℤ) (p : ℝ × ℝ) : ModeCoefficients :=
  let i := (decodeWeights s w).classOf (labelHarmonic D.azimuthOrder ι)
  ((sampledPointData s b w D ef mf q ι p).withDerivativeSamples
    (packedDerivativeSamples s w i (planePoint p))).coefficients

/-- A lower evaluator for all five resolved coefficients. The proof checks
that each conservative derivative substitution goes in the direction needed
by the actual coefficient inequalities. -/
theorem packedDerivativeCoefficients_lower (s : WeightEnclosure.Layout width c e m)
    (b : BoundLayout width e m) (w : Tensor (CVec width)) (D : CellLayerData k (Fin c) e m)
    (ef : (Fin k → ℝ) → Fin e → ℝ) (mf : (Fin k → ℝ) → Fin m → ℝ)
    (q : Fin k → ℝ) (ι : ℤ × ℤ) (p : ℝ × ℝ)
    (valid : IsWeightValues (decodeWeights s w))
    (smoothD : ∀ i, ContDiffAt ℝ 2 (((decodeWeights s w).strainWeight i).eval (decodeWeights s w).chart)
      (planePoint p))
    (smoothZ : ∀ i, ContDiffAt ℝ 2 (((decodeWeights s w).vorticityWeight i).eval (decodeWeights s w).chart)
      (planePoint p)) :
    let V := withWeightBounds s b w D ef mf
    (∀ j, 0 ≤ ((V.pieces q).epsP j).speed (planePoint p)) →
    (∀ j, 0 ≤ ((V.pieces q).muP j).speed (planePoint p)) →
    CoefficientsLE (packedDerivativeCoefficients s b w D ef mf q ι p)
      (ModeCoefficients.ofPieces (V.pieces q) (V.cert.period q) (V.bounds q) V.cert.weightFn V.azimuthOrder ι p) := by
  intro V eSpeed mSpeed
  let base := exactPointData (V.pieces q) (V.cert.period q) (V.bounds q) V.cert.weightFn V.azimuthOrder ι p
  have positive : PositivePieceData base :=
    exactPointData_positive_of_weights (decodeWeights s w) valid (ef q) (mf q)
      (fun j => ((V.pieces q).epsP j).speed) (fun j => ((V.pieces q).muP j).speed)
      (V.cert.period q) (V.bounds q) V.cert.weightFn V.azimuthOrder ι p eSpeed mSpeed
  rw [← modeCoefficients_eq]
  unfold packedDerivativeCoefficients
  rw [sampledPointData_eq s b w D ef mf q ι p]
  let i := (V.pieces q).classOf (labelHarmonic V.azimuthOrder ι)
  have h := packedDerivativeSamples_sound s b w D ef mf q i (planePoint p) valid (smoothD i) (smoothZ i)
  exact base.coefficients_derivative_lower _ positive ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩

/-- Conservative setwise coefficients, with the membership, frequencies,
and interaction bounds from the same set entry used by the paper. -/
def packedLowPointCoefficients (s : WeightEnclosure.Layout width c e m) (b : BoundLayout width e m)
    (w : Tensor (CVec width)) (D : CellLayerData k (Fin c) e m)
    (ef : (Fin k → ℝ) → Fin e → ℝ) (mf : (Fin k → ℝ) → Fin m → ℝ)
    (q : Fin k → ℝ) (B : SetPieceBounds (Fin c) e m) (p : ℝ × ℝ) : PointCoef :=
  let base := lowPointData B (sampledPieces s b w (ef q) (mf q))
    (sampledBounds s.length b w (decodeWeights s w).chart) D.cert.weightFn p
  let a := (base.withDerivativeSamples (packedDerivativeSamples s w B.cls (planePoint p))).coefficients
  ⟨a.hess,a.curlHess,a.curl,a.strain,a.velocity,0⟩

theorem packedLowPointCoefficients_lower (s : WeightEnclosure.Layout width c e m)
    (b : BoundLayout width e m) (w : Tensor (CVec width)) (D : CellLayerData k (Fin c) e m)
    (ef : (Fin k → ℝ) → Fin e → ℝ) (mf : (Fin k → ℝ) → Fin m → ℝ)
    (q : Fin k → ℝ) (B : SetPieceBounds (Fin c) e m) (p : ℝ × ℝ)
    (valid : IsWeightValues (decodeWeights s w))
    (smoothD : ContDiffAt ℝ 2 (((decodeWeights s w).strainWeight B.cls).eval (decodeWeights s w).chart)
      (planePoint p))
    (smoothZ : ContDiffAt ℝ 2 (((decodeWeights s w).vorticityWeight B.cls).eval (decodeWeights s w).chart)
      (planePoint p)) :
    let V := withWeightBounds s b w D ef mf
    (∀ j, 0 ≤ ((V.pieces q).epsP j).speed (planePoint p)) →
    (∀ j, 0 ≤ ((V.pieces q).muP j).speed (planePoint p)) →
    CoefficientsLE (pointModeCoefficients (packedLowPointCoefficients s b w D ef mf q B p))
      (pointModeCoefficients (B.lowCoef (V.pieces q) (V.bounds q) V.cert.weightFn p)) := by
  intro V eSpeed mSpeed
  let base := lowPointData B (V.pieces q) (V.bounds q) V.cert.weightFn p
  have positive : PositivePieceData base :=
    lowPointData_positive_of_weights (decodeWeights s w) valid (ef q) (mf q)
      (fun j => ((V.pieces q).epsP j).speed) (fun j => ((V.pieces q).muP j).speed)
      B (V.bounds q) V.cert.weightFn p eSpeed mSpeed
  have hL : (decodeWeights s w).chart.L0 = (w (vecCoord s.length)).re := rfl
  rw [← lowCoefficients_eq]
  unfold packedLowPointCoefficients
  rw [sampledPieces_eq s b w (ef q) (mf q),sampledBounds_eq s.length b w _ hL]
  have h := packedDerivativeSamples_sound s b w D ef mf q B.cls (planePoint p) valid smoothD smoothZ
  exact base.coefficients_derivative_lower _ positive ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩

end
end AlpogeBuckmaster.Translation.CoefficientEnclosure
