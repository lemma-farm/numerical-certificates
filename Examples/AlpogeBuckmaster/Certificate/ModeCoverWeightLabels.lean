import Certificate.InstanceDataReflection
import Certificate.ModeCoverLabels

namespace AlpogeBuckmaster.Translation.WeightEnclosure.LabelAlignment

open NumericalCertificates RealNode Breakdown.CertCell

/-- Use the installed class on singleton buckets and the weight dictionary's
default class on both tails. -/
def classes (W : WeightEnclosure.Layout width c e m) (s : ModeCoverLabels.Layout e m) :
    s.Bucket → Fin c
  | .inl ι => W.classOf (labelHarmonic s.azimuth ι.val)
  | .inr _ => W.defaultClass

/-- All layout obligations are comparisons of finite dictionaries. The signed
native class keys pull back to exceptions alongside the piece supports. -/
def Valid (W : WeightEnclosure.Layout width c e m) (catalog : Finset Label) (order : ℕ)
    (s : ModeCoverLabels.Layout e m) : Prop :=
  0 < s.azimuth ∧ order = s.azimuth ∧
    (∀ β, (W.eps β).modes = s.eps β) ∧
    (∀ β, (W.mu β).modes = s.mu β) ∧
    catalog ⊆ s.harmonics ∧
    (InstanceData.classLabels W).image (ModeCoverLabels.inverseLabel s.azimuth) ⊆ s.exceptions

instance (W : WeightEnclosure.Layout width c e m) (catalog : Finset Label) (order : ℕ)
    (s : ModeCoverLabels.Layout e m) : Decidable (Valid W catalog order s) := by
  unfold Valid
  infer_instance

def check (W : WeightEnclosure.Layout width c e m) (catalog : Finset Label) (order : ℕ)
    (s : ModeCoverLabels.Layout e m) : Region P T :=
  ⟨[[]], .bind (t := R0) (∑ᵀ over [] =>
    Expr.toReal (.integer (if Valid W catalog order s then 1 else 0)))
    (.ret (.cons .here .nil))⟩

end AlpogeBuckmaster.Translation.WeightEnclosure.LabelAlignment
