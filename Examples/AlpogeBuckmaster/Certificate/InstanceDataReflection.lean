import Certificate.WeightEnclosure
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.InstanceData
open NumericalCertificates ComplexNode Breakdown.CertCell WeightEnclosure

structure Mirrors (classes epsCount muCount : ℕ) where
  classesOf : Equiv.Perm (Fin classes)
  eps : Equiv.Perm (Fin epsCount)
  mu : Equiv.Perm (Fin muCount)

def classLabels (s : WeightEnclosure.Layout width c nE nM) : Finset (ℤ × ℤ) :=
  let reps := (s.classTable.map Prod.fst).toFinset
  reps ∪ reps.image Neg.neg

/-- The class lookup and its flipped lookup may differ from the default only
on these labels. -/
def reflectedLabels (s : WeightEnclosure.Layout width c nE nM) : Finset (ℤ × ℤ) :=
  classLabels s ∪ (classLabels s).image flipLabel

def Mirrors.Valid (s : WeightEnclosure.Layout width c nE nM) (m : Mirrors c nE nM) : Prop :=
  m.classesOf s.defaultClass = s.defaultClass ∧
  (∀ i ∈ reflectedLabels s, s.classOf (flipLabel i) = m.classesOf (s.classOf i)) ∧
  (∀ i, (s.eps (m.eps i)).modes = (s.eps i).modes.image flipLabel) ∧
  ∀ i, (s.mu (m.mu i)).modes = (s.mu i).modes.image flipLabel

instance mirrorsValidDecidable (s : WeightEnclosure.Layout width c nE nM) (m : Mirrors c nE nM) :
    Decidable (m.Valid s) := by
  unfold Mirrors.Valid
  infer_instance

def reflectionCertificate (s : WeightEnclosure.Layout width c nE nM) (m : Mirrors c nE nM) :
    Certificate (CVec width) [R0] where
  premise := ⟨[[]],tensorMap [_w,ε] => yieldTensors [ε]⟩
  conclusion := ⟨[[]],tensorMap [_w,_ε] =>
    letTensor check : R0 := ∑ᵀ over [] => if m.Valid s then 1 else 0;
    yieldTensors [check]⟩

end AlpogeBuckmaster.Translation.InstanceData
