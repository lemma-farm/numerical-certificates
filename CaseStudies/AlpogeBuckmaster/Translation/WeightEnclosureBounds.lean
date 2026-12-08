import Certificate.WeightEnclosureBounds
import Translation.WeightEnclosure

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates ComplexNode Breakdown Breakdown.CertCell GivenShape
open Breakdown.CellCert.GivenFields (ChartParams)
open ScalarShape
noncomputable section

def decodeChartBound (s : ChartBoundLayout width) (w : Tensor (CVec width)) : ChartBound :=
  ⟨decodeStep s.step w,s.tPower,readReal w s.origin⟩

def zeroBound : ChartBound :=
  ⟨⟨⟨[0,1],[0,1]⟩,fun _ _ => 0,fun _ _ => 0,0⟩,0,0⟩

def decodeAmplitude (s : BoundLayout width e m) (w : Tensor (CVec width))
    (select : HarmonicLayout width → ChartBoundLayout width) (β : Label) : ChartBound :=
  ((s.harmonics.find? (fun h => h.label == β)).map (fun h => decodeChartBound (select h) w)).getD zeroBound

def decodeBoundValues (s : BoundLayout width e m) (w : Tensor (CVec width))
    (chart : ChartParams) : BoundValues where
  chart := chart
  harmonics := s.labels
  ampW := decodeAmplitude s w HarmonicLayout.velocity
  ampGradW := decodeAmplitude s w HarmonicLayout.gradient
  ampVort := decodeAmplitude s w HarmonicLayout.vorticity
  ampGradVort := decodeAmplitude s w HarmonicLayout.vorticityGradient
  supVort := decodeChartBound s.supVorticity w
  supGradVort := decodeChartBound s.supVorticityGradient w

/-- The pieces share their static charts and step data across all parameters.
The affine frame inputs may vary with the parameter. -/
def withWeightBounds (s : Layout width c e m) (b : BoundLayout width e m) (w : Tensor (CVec width))
    (D : CellLayerData k (Fin c) e m)
    (epsFrame : (Fin k → ℝ) → Fin e → ℝ) (muFrame : (Fin k → ℝ) → Fin m → ℝ) :
    CellLayerData k (Fin c) e m :=
  let W := decodeWeights s w
  {D with
    cert := {D.cert with model := fun _ => D.given}
    pieces := fun q => W.pieces (epsFrame q) (muFrame q)
      (fun β => (decodeChartBound (b.epsSpeed β) w).eval W.chart)
      (fun β => (decodeChartBound (b.muSpeed β) w).eval W.chart)
    bounds := fun _ => (decodeBoundValues b w W.chart).bounds
    coercivity := W.c}

def decodeBoundsEntry (s : Layout width c e m) (b : BoundLayout width e m) (w : Tensor (CVec width))
    (D : CellLayerData k (Fin c) e m)
    (epsFrame : (Fin k → ℝ) → Fin e → ℝ) (muFrame : (Fin k → ℝ) → Fin m → ℝ) :
    BoundValuesEntry (withWeightBounds s b w D epsFrame muFrame) where
  valueSets := fun _ => decodeBoundValues b w (decodeWeights s w).chart
  speedChart := (decodeWeights s w).chart
  epsSpeed i := decodeChartBound (b.epsSpeed i) w
  muSpeed i := decodeChartBound (b.muSpeed i) w

theorem boundValuesEntry_valid (s : Layout width c e m) (b : BoundLayout width e m) (w : Tensor (CVec width))
    (D : CellLayerData k (Fin c) e m)
    (epsFrame : (Fin k → ℝ) → Fin e → ℝ) (muFrame : (Fin k → ℝ) → Fin m → ℝ) :
    IsBoundValuesEntry (withWeightBounds s b w D epsFrame muFrame)
      (decodeBoundsEntry s b w D epsFrame muFrame) :=
  ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩

theorem boxUniform (s : Layout width c e m) (b : BoundLayout width e m) (w : Tensor (CVec width))
    (D : CellLayerData k (Fin c) e m)
    (epsFrame : (Fin k → ℝ) → Fin e → ℝ) (muFrame : (Fin k → ℝ) → Fin m → ℝ) :
    IsBoxUniform (withWeightBounds s b w D epsFrame muFrame) := by
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,?_,?_,
    fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  · intro q hq β
    rfl
  · intro q hq β
    rfl

end
end AlpogeBuckmaster.Translation.WeightEnclosure
