import Certificate.WeightEnclosureFlip

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates ComplexNode

/-- The static harmonic dictionary names the row read for each flipped label.
Only table indices and integer labels enter this layout check. -/
structure FlipIndex (b : BoundLayout width e m) where
  epsMirror : Equiv.Perm (Fin e)
  muMirror : Equiv.Perm (Fin m)
  opposite : Fin b.harmonics.length → Fin b.harmonics.length
  located : ∀ j, b.harmonics.find? (fun h =>
    h.label == ((b.harmonics.get j).label.1,-(b.harmonics.get j).label.2)) = some (b.harmonics.get (opposite j))

def amplitudeColumns (width : ℕ) : List (HarmonicLayout width → ChartBoundLayout width) :=
  [HarmonicLayout.velocity,HarmonicLayout.gradient,HarmonicLayout.vorticity,HarmonicLayout.vorticityGradient]

def flipPairs (b : BoundLayout width e m) (idx : FlipIndex b) :
    List (ChartBoundLayout width × ChartBoundLayout width) :=
  ((List.finRange e).map fun j => (b.epsSpeed (idx.epsMirror j),b.epsSpeed j)) ++
  ((List.finRange m).map fun j => (b.muSpeed (idx.muMirror j),b.muSpeed j)) ++
  [(b.supVorticity,b.supVorticity),(b.supVorticityGradient,b.supVorticityGradient)] ++
  (List.finRange b.harmonics.length).flatMap fun j =>
    (amplitudeColumns width).map fun col => (col (b.harmonics.get (idx.opposite j)),col (b.harmonics.get j))

/-- Read both halves of each harmonic and supremum table from one candidate. -/
def flipCertificate (b : BoundLayout width e m) (idx : FlipIndex b) : Certificate (CVec width) Tests where
  premise := ⟨[[]],tensorMap [_w,ε] => yieldTensors [ε]⟩
  conclusion := ((flipPairs b idx).map fun p => chartBoundFlipCheck p.1 p.2).foldr Region.inter ⟨[],.ret .nil⟩

end AlpogeBuckmaster.Translation.WeightEnclosure
