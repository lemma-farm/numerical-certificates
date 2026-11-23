import Certificate.ProfileField
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.InstanceData
open NumericalCertificates Breakdown.CertCell

/-- The two integers in the actuator bound are the temporal index and its
difference from the azimuth label. Their finite rectangle determines the band. -/
def actuatorBand (jmax : ℕ) : Finset (ℤ × ℤ) :=
  let indices := Finset.Icc (-(jmax : ℤ)) jmax
  (indices ×ˢ indices).image fun p => (p.1-p.2,p.1)

/-- Piece membership tests both signs of each harmonic. -/
def excludedHarmonics (m jmax : ℕ) : Finset (ℤ × ℤ) :=
  let hs := (actuatorBand jmax).image (labelHarmonic m)
  hs ∪ hs.image Neg.neg

/-- Only the finite member labels and their orbit closure affect the modes. -/
def fieldModes (members : List ProfileField.Member) : Finset (ℤ × ℤ) :=
  let keys := members.map (fun r : ProfileField.Member => ({
    label := (r.label.1,r.label.2.1)
    phaseIndex := r.label.2.2 } : GivenShape.FieldKey))
  (GivenShape.orbitClosure keys.toFinset).image GivenShape.FieldKey.label

structure ModeLayout (k nE nM : ℕ) where
  azimuth : ℕ
  actuatorRange : ℕ
  actuators : Fin k → Finset (ℤ × ℤ)
  eps : Fin nE → Finset (ℤ × ℤ)
  mu : Fin nM → Finset (ℤ × ℤ)

def ModeLayout.Valid (s : ModeLayout k nE nM) : Prop :=
  0 < s.azimuth ∧
  (∀ i, s.actuators i ⊆ actuatorBand s.actuatorRange) ∧
  (∀ β, Disjoint (s.eps β) (excludedHarmonics s.azimuth s.actuatorRange)) ∧
  ∀ β, Disjoint (s.mu β) (excludedHarmonics s.azimuth s.actuatorRange)

instance (s : ModeLayout k nE nM) : Decidable s.Valid := by
  unfold ModeLayout.Valid
  infer_instance

/-- All mode tests are finite and depend on the layout labels. -/
def modeCertificate (P : TensorTy) (s : ModeLayout k nE nM) : Certificate P [R0] where
  premise := ⟨[[]],tensorMap [_w, ε] => yieldTensors [ε]⟩
  conclusion := ⟨[[]],tensorMap [_w, _ε] =>
    letTensor passed : R0 := ∑ᵀ over [] => if s.Valid then 1 else 0;
    yieldTensors [passed]⟩

end AlpogeBuckmaster.Translation.InstanceData
