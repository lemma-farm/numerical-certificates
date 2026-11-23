import Certificate.WeightEnclosure

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates ComplexNode

structure ChartBoundLayout (width : ℕ) where
  step : StepBlock width
  tPower : ℤ
  origin : Fin width

structure HarmonicLayout (width : ℕ) where
  label : Label
  velocity : ChartBoundLayout width
  gradient : ChartBoundLayout width
  vorticity : ChartBoundLayout width
  vorticityGradient : ChartBoundLayout width

structure BoundLayout (width epsCount muCount : ℕ) where
  harmonics : List (HarmonicLayout width)
  supVorticity : ChartBoundLayout width
  supVorticityGradient : ChartBoundLayout width
  epsSpeed : Fin epsCount → ChartBoundLayout width
  muSpeed : Fin muCount → ChartBoundLayout width

def BoundLayout.labels (s : BoundLayout width e m) : Finset Label :=
  (s.harmonics.map HarmonicLayout.label).toFinset

def BoundLayout.blocks (s : BoundLayout width e m) : List (ChartBoundLayout width) :=
  [s.supVorticity,s.supVorticityGradient] ++
    s.harmonics.flatMap (fun h => [h.velocity,h.gradient,h.vorticity,h.vorticityGradient]) ++
    (List.finRange e).map s.epsSpeed ++ (List.finRange m).map s.muSpeed

def chartBoundMesh (s : ChartBoundLayout width) : Region (CVec width) Tests :=
  (stepRadial s.step).inter (stepTransverse s.step)

/-- Every bound and speed uses a finite step table. Its mesh must be valid
even if the corresponding mode is absent in the reference field. -/
def boundCertificate (s : BoundLayout width e m) : Certificate (CVec width) Tests where
  premise := ⟨[[]],tensorMap [_w,ε] => yieldTensors [ε]⟩
  conclusion := (s.blocks.map chartBoundMesh).foldr Region.inter ⟨[],.ret .nil⟩

end AlpogeBuckmaster.Translation.WeightEnclosure
