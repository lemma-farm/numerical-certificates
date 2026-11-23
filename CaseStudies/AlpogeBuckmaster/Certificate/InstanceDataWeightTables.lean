import Certificate.InstanceDataWeightReflected
import Certificate.InstanceDataFrames
import Certificate.WeightEnclosureFlipFamilies

namespace AlpogeBuckmaster.Translation.InstanceData
open NumericalCertificates ComplexNode WeightEnclosure

structure WeightTableLayout (width classes k nE nM : ℕ) where
  weights : WeightEnclosure.Layout width classes nE nM
  bounds : BoundLayout width nE nM
  flips : FlipIndex bounds
  classes : Equiv.Perm (Fin classes)
  epsFrame : FrameLayout width k nE
  muFrame : FrameLayout width k nM

abbrev WeightTableLayout.mirrors (s : WeightTableLayout width c k nE nM) : Mirrors c nE nM :=
  ⟨s.classes,s.flips.epsMirror,s.flips.muMirror⟩

def weightCoercivityCheck (s : WeightTableLayout width c k nE nM) : Region (CVec width) [R0] :=
  ⟨[[]], tensorMap [w,ε] =>
    letTensor c : R0 := CellRows.endpoint w s.weights.coercivity;
    letTensor margin : R0 := ∑ᵀ over [c,ε] => ε - |c-3/50|;
    yieldTensors [margin]⟩

/-- The weight shapes, speed and frame reflections, and the reported
coercivity use a single packed coefficient vector. -/
def weightTableCertificate (s : WeightTableLayout width c k nE nM) : Certificate (CVec width) [R0] where
  premise := (reflectedWeightCertificate s.weights s.mirrors).premise
  conclusion :=
    (reflectedWeightCertificate s.weights s.mirrors).conclusion.inter
      ((flipCertificate s.bounds s.flips).conclusion.inter
        ((frameCertificate s.epsFrame s.flips.epsMirror).conclusion.inter
          ((frameCertificate s.muFrame s.flips.muMirror).conclusion.inter (weightCoercivityCheck s))))

end AlpogeBuckmaster.Translation.InstanceData
