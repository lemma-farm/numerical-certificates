import Certificate.WeightDerivativeShare
import Certificate.ModeCoverLabels

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure
open NumericalCertificates RealNode ComplexNode
open WeightEnclosure (BoundLayout HarmonicLayout ChartBoundLayout chartBoundInput)
open ModeCoverLabels (inwardWeight outwardWeight signedMember)
open private sumShareMaps from Certificate.WeightDerivativeShare

abbrev HarmonicQuery (width : ℕ) := [CVec width,Vec 3]
abbrev EpsHarmonicSamples := [R0,R0,R0,R0,R0,R0,R0,R0,R0]
abbrev MuHarmonicSamples := [R0,R0,R0,R0,R0]

private def harmonicConst (value : ℕ) : TensorMap Γ [R0] :=
  .bind ((∑ᵀ over [] => Expr.toReal (.integer value)) : Step Γ R0) (.ret (.cons .here .nil))

private def harmonicScale (n : ℕ) : TensorMap [R0] [R0] :=
  tensorMap [a] =>
    letTensor contribution : R0 := ∑ᵀ over [a] => Expr.toReal (.integer n)*a;
    yieldTensors [contribution]

private def harmonicTerm (length : Fin width) (bounds : BoundLayout width e m)
    (pick : HarmonicLayout width → ChartBoundLayout width) (weight : WeightEnclosure.Label → ℕ)
    (β : WeightEnclosure.Label) : TensorMap (HarmonicQuery width) [R0] :=
  match bounds.harmonics.find? (fun row => row.label == β) with
  | none => harmonicConst 0
  | some row => (chartBoundInput length (pick row)).pipeMaps (harmonicScale (weight β))

/-- Read one supported amplitude and pad missing harmonic labels with zero. -/
def paddedHarmonicMap (length : Fin width) (bounds : BoundLayout width e m)
    (pick : HarmonicLayout width → ChartBoundLayout width) (β : WeightEnclosure.Label) :
    TensorMap (HarmonicQuery width) [R0] :=
  harmonicTerm length bounds pick (fun _ => 1) β

/-- Evaluate the first packed row of each distinct harmonic, with its static multiplicity. -/
def harmonicContraction (length : Fin width) (bounds : BoundLayout width e m)
    (pick : HarmonicLayout width → ChartBoundLayout width) (weight : WeightEnclosure.Label → ℕ) :
    TensorMap (HarmonicQuery width) [R0] :=
  sumShareMaps ((bounds.harmonics.map HarmonicLayout.label).dedup.map
    (harmonicTerm length bounds pick weight))

def harmonicSumMap (length : Fin width) (bounds : BoundLayout width e m) :
    TensorMap (HarmonicQuery width) [R0] :=
  harmonicContraction length bounds HarmonicLayout.gradient (fun _ => 1)

private def memberMap (pieces : Finset WeightEnclosure.Label) (ξ : WeightEnclosure.Label) :
    TensorMap (HarmonicQuery width) [R0] :=
  harmonicConst (if signedMember pieces ξ then 1 else 0)

/-- Membership, four inward amplitudes and four outward amplitudes for one epsilon piece. -/
def epsHarmonicMap (s : WeightEnclosure.Layout width c e m) (bounds : BoundLayout width e m)
    (ξ : WeightEnclosure.Label) (i : Fin e) : TensorMap (HarmonicQuery width) EpsHarmonicSamples :=
  let modes := (s.eps i).modes
  let inMap := fun pick => harmonicContraction s.length bounds pick (inwardWeight modes ξ)
  let outMap := fun pick => harmonicContraction s.length bounds pick (outwardWeight modes ξ)
  (memberMap modes ξ).pairMaps
    ((inMap HarmonicLayout.velocity).pairMaps
      ((inMap HarmonicLayout.gradient).pairMaps
        ((inMap HarmonicLayout.vorticity).pairMaps
          ((inMap HarmonicLayout.vorticityGradient).pairMaps
            ((outMap HarmonicLayout.velocity).pairMaps
              ((outMap HarmonicLayout.gradient).pairMaps
                ((outMap HarmonicLayout.vorticity).pairMaps (outMap HarmonicLayout.vorticityGradient))))))))

/-- Membership and the inward and outward velocity and gradient amplitudes for one mu piece. -/
def muHarmonicMap (s : WeightEnclosure.Layout width c e m) (bounds : BoundLayout width e m)
    (ξ : WeightEnclosure.Label) (i : Fin m) : TensorMap (HarmonicQuery width) MuHarmonicSamples :=
  let modes := (s.mu i).modes
  let inMap := fun pick => harmonicContraction s.length bounds pick (inwardWeight modes ξ)
  let outMap := fun pick => harmonicContraction s.length bounds pick (outwardWeight modes ξ)
  (memberMap modes ξ).pairMaps
    ((inMap HarmonicLayout.velocity).pairMaps ((inMap HarmonicLayout.gradient).pairMaps
      ((outMap HarmonicLayout.velocity).pairMaps (outMap HarmonicLayout.gradient))))

end AlpogeBuckmaster.Translation.CoefficientEnclosure
