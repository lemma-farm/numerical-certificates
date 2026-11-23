import Translation.CoefficientEnclosure
import Translation.ChartBoundEvaluation

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure
open Breakdown Breakdown.CertCell Breakdown.CertCell.ScalarShape
open Breakdown.CellCert.GivenFields (ChartParams)
open NumericalCertificates RealNode ComplexNode
open WeightEnclosure (BoundLayout HarmonicLayout ChartBoundLayout decodeWeights decodeChartBound
  decodeAmplitude decodeBoundValues chartBoundInput chartBoundInput_eval zeroBound withWeightBounds)
noncomputable section

/-- Read a speed or amplitude from the original finite Cartesian chart-bound program. -/
def chartSample (length : Fin width) (b : ChartBoundLayout width)
    (w : Tensor (CVec width)) (y : Space) : ℝ :=
  ((chartBoundInput length b).eval (.cons w (.cons (fun u => y (u 0)) .nil))).get .here
    (fun i => Fin.elim0 i)

theorem chartSample_eq (length : Fin width) (b : ChartBoundLayout width)
    (w : Tensor (CVec width)) (P : ChartParams) (hL : P.L0 = (w (vecCoord length)).re) (y : Space) :
    chartSample length b w y = (decodeChartBound b w).eval P y := by
  unfold chartSample
  rw [chartBoundInput_eval length b w y P hL]
  rfl

private def amplitudeSample (length : Fin width) (b : BoundLayout width e m) (w : Tensor (CVec width))
    (P : ChartParams) (pick : HarmonicLayout width → ChartBoundLayout width) (β : ℤ × ℤ) (y : Space) : ℝ :=
  match b.harmonics.find? (fun row => row.label == β) with
  | some row => chartSample length (pick row) w y
  | none => zeroBound.eval P y

private theorem amplitudeSample_eq (length : Fin width) (b : BoundLayout width e m) (w : Tensor (CVec width))
    (P : ChartParams) (hL : P.L0 = (w (vecCoord length)).re)
    (pick : HarmonicLayout width → ChartBoundLayout width) (β : ℤ × ℤ) (y : Space) :
    amplitudeSample length b w P pick β y = (decodeAmplitude b w pick β).eval P y := by
  unfold amplitudeSample decodeAmplitude
  cases hf : b.harmonics.find? (fun row => row.label == β)
  · rfl
  · exact chartSample_eq _ _ _ _ hL _

def sampledBounds (length : Fin width) (b : BoundLayout width e m) (w : Tensor (CVec width))
    (P : ChartParams) : HarmonicBounds where
  harmonics := b.labels
  ampW := amplitudeSample length b w P HarmonicLayout.velocity
  ampGradW := amplitudeSample length b w P HarmonicLayout.gradient
  ampVort := amplitudeSample length b w P HarmonicLayout.vorticity
  ampGradVort := amplitudeSample length b w P HarmonicLayout.vorticityGradient
  supVort := chartSample length b.supVorticity w
  supGradVort := chartSample length b.supVorticityGradient w

theorem sampledBounds_eq (length : Fin width) (b : BoundLayout width e m) (w : Tensor (CVec width))
    (P : ChartParams) (hL : P.L0 = (w (vecCoord length)).re) :
    sampledBounds length b w P = (decodeBoundValues b w P).bounds := by
  have amp (pick : HarmonicLayout width → ChartBoundLayout width) :
      amplitudeSample length b w P pick = fun β y => (decodeAmplitude b w pick β).eval P y :=
    funext fun β => funext fun y => amplitudeSample_eq length b w P hL pick β y
  have bound (x : ChartBoundLayout width) :
      chartSample length x w = (decodeChartBound x w).eval P :=
    funext (chartSample_eq length x w P hL)
  simp only [sampledBounds, amp, bound, decodeBoundValues, BoundValues.bounds]

/-- The speed and harmonic slots use the checked Cartesian chart programs.
The remaining weight and derivative samples are those of the decoded pieces. -/
def packedModeCoefficients (s : WeightEnclosure.Layout width c e m) (b : BoundLayout width e m)
    (w : Tensor (CVec width)) (D : CellLayerData k (Fin c) e m)
    (epsFrame : (Fin k → ℝ) → Fin e → ℝ) (muFrame : (Fin k → ℝ) → Fin m → ℝ)
    (q : Fin k → ℝ) (ι : ℤ × ℤ) (p : ℝ × ℝ) : ModeCoefficients :=
  let W := decodeWeights s w
  let pieces := W.pieces (epsFrame q) (muFrame q)
    (fun i => chartSample s.length (b.epsSpeed i) w) (fun i => chartSample s.length (b.muSpeed i) w)
  modeCoefficients pieces (D.cert.period q) (sampledBounds s.length b w W.chart)
    D.cert.weightFn D.azimuthOrder ι p

theorem packedModeCoefficients_eq (s : WeightEnclosure.Layout width c e m) (b : BoundLayout width e m)
    (w : Tensor (CVec width)) (D : CellLayerData k (Fin c) e m)
    (epsFrame : (Fin k → ℝ) → Fin e → ℝ) (muFrame : (Fin k → ℝ) → Fin m → ℝ)
    (q : Fin k → ℝ) (ι : ℤ × ℤ) (p : ℝ × ℝ) :
    let U := withWeightBounds s b w D epsFrame muFrame
    packedModeCoefficients s b w D epsFrame muFrame q ι p =
      ModeCoefficients.ofPieces (U.pieces q) (U.cert.period q) (U.bounds q)
        U.cert.weightFn U.azimuthOrder ι p := by
  have hL : (decodeWeights s w).chart.L0 = (w (vecCoord s.length)).re := rfl
  have bounds := sampledBounds_eq s.length b w (decodeWeights s w).chart hL
  have speed (x : ChartBoundLayout width) :
      chartSample s.length x w = (decodeChartBound x w).eval (decodeWeights s w).chart :=
    funext (chartSample_eq s.length x w (decodeWeights s w).chart hL)
  simp only [packedModeCoefficients, bounds, speed, modeCoefficients_eq, withWeightBounds]

end
end AlpogeBuckmaster.Translation.CoefficientEnclosure
