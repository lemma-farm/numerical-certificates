import Auxiliary.TreeRowReasonPartMetadata
import Translation.TreeCandidateData

namespace AlpogeBuckmaster.Translation.TreeRowReason
open NumericalCertificates RealNode Breakdown.CertCell Assembly
open Breakdown.CellCert.CellCoordinates (SkeletonKey)
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

private def bit (b : Bool) : ℤ := if b then 1 else 0

private theorem bit_isSome_zero {o : Option α} : bit o.isSome = 0 ↔ o = none := by
  cases o <;> simp [bit]

private theorem bit_injective : Function.Injective bit := by
  intro a b h
  cases a <;> cases b <;> simp_all [bit]

/-- Missing cell and multiplier addresses, present key metadata, and agreement on its label, key ID and part. -/
def presentPartMetadata (s : TreeCandidate.Layout R) (label : ℤ × ℤ) (id : Fin s.keys)
    (imag : Bool) (a : Fin s.slaved) : Tensor (Flags 7) := fun o =>
  let key := s.slavedKey a
  ![bit (s.evalCell a).isSome, bit (s.evalKappa a).isSome, bit key.isNone,
    (key.map fun p => p.1.1).getD 0 - label.1, (key.map fun p => p.1.2).getD 0 - label.2,
    (key.map fun p => (p.2.val : ℤ)).getD 0 - id.val, bit (s.evalImag a) - bit imag] (o 0)

def PresentPartChecks (s : TreeCandidate.Layout R) (label : ℤ × ℤ) (id : Fin s.keys)
    (imag : Bool) (a : Fin s.slaved) : Prop := MetadataEqualChecks (presentPartMetadata s label id imag a)

theorem PresentPartChecks.keyVar {s : TreeCandidate.Layout R} {label : ℤ × ℤ} {id : Fin s.keys}
    {imag : Bool} {a : Fin s.slaved} (checks : PresentPartChecks s label id imag a)
    (d : TreeCandidate.Tables s) : IsKeyVar (TreeCandidate.decode s d) label (s.dictionary id) imag a := by
  have equal := (metadataEqualChecks_iff _).mp checks
  have cell : s.evalCell a = none := bit_isSome_zero.mp (equal 0)
  have kappa : s.evalKappa a = none := bit_isSome_zero.mp (equal 1)
  obtain ⟨key, hk⟩ : ∃ p, s.slavedKey a = some p := by
    cases h : s.slavedKey a with
    | none =>
      have present := equal 2
      simp [presentPartMetadata, vecCoord, h, bit] at present
    | some p => exact ⟨p, rfl⟩
  have first : key.1.1 = label.1 := by
    simpa [presentPartMetadata, vecCoord, hk, sub_eq_zero] using equal 3
  have second : key.1.2 = label.2 := by
    simpa [presentPartMetadata, vecCoord, hk, sub_eq_zero] using equal 4
  have keyId : key.2 = id := by
    have castEq : (key.2.val : ℤ) = id.val := by
      simpa [presentPartMetadata, vecCoord, hk, sub_eq_zero] using equal 5
    exact Fin.ext (by exact_mod_cast castEq)
  have part : s.evalImag a = imag := bit_injective (sub_eq_zero.mp (equal 6))
  refine ⟨cell, kappa, ?_, part⟩
  change (s.slavedKey a).map (fun p => (p.1, s.dictionary p.2)) = some (label, s.dictionary id)
  rw [hk]
  exact congrArg some (Prod.ext (Prod.ext first second) (congrArg s.dictionary keyId))

def gaugePartMetadata (s : TreeCandidate.Layout R) (d : TreeCandidate.Tables s)
    (label : ℤ × ℤ) (id : Fin s.keys) (c : Fin s.gaugeClasses) : Tensor (Flags 3) := fun o =>
  ![(d.gauge.labels c).1 - label.1, (d.gauge.labels c).2 - label.2,
    (d.gauge.deleted c).val - (id.val : ℤ)] (o 0)

private theorem gaugePartMetadata_iff (s : TreeCandidate.Layout R) (d : TreeCandidate.Tables s)
    (label : ℤ × ℤ) (id : Fin s.keys) (c : Fin s.gaugeClasses) :
    (∀ i : Fin 3, gaugePartMetadata s d label id c (vecCoord i) = 0) ↔
      d.gauge.labels c = label ∧ d.gauge.deleted c = id := by
  constructor
  · intro equal
    have first : (d.gauge.labels c).1 = label.1 := sub_eq_zero.mp (equal 0)
    have second : (d.gauge.labels c).2 = label.2 := sub_eq_zero.mp (equal 1)
    have keyId : ((d.gauge.deleted c).val : ℤ) = id.val := sub_eq_zero.mp (equal 2)
    exact ⟨Prod.ext first second, Fin.ext (by exact_mod_cast keyId)⟩
  · rintro ⟨sameLabel, sameKey⟩ i
    fin_cases i <;> simp [gaugePartMetadata, vecCoord, sameLabel, sameKey]

def GaugeRetainedChecks (s : TreeCandidate.Layout R) (d : TreeCandidate.Tables s)
    (label : ℤ × ℤ) (id : Fin s.keys) : Prop :=
  ∀ c : Fin s.gaugeClasses, MetadataMismatchChecks (gaugePartMetadata s d label id c)

theorem gauge_deleted_iff {s : TreeCandidate.Layout R} (d : TreeCandidate.Tables s)
    (unique : Function.Injective s.dictionary) (label : ℤ × ℤ) (id : Fin s.keys) :
    (TreeCandidate.decode s d).gauge.DeletedOmitted label (s.dictionary id) ↔
      ∃ c : Fin s.gaugeClasses, d.gauge.labels c = label ∧ d.gauge.deleted c = id := by
  change (∃ c : Fin s.gaugeClasses,
    (d.gauge.labels c, s.dictionary (d.gauge.deleted c)) = (label, s.dictionary id)) ↔ _
  simp only [Prod.mk.injEq, unique.eq_iff]

theorem gauge_retained_of_checks {s : TreeCandidate.Layout R} {d : TreeCandidate.Tables s}
    {label : ℤ × ℤ} {id : Fin s.keys} {key : SkeletonKey} (unique : Function.Injective s.dictionary)
    (checks : GaugeRetainedChecks s d label id) (physical : s.dictionary id = key) :
    ¬ (TreeCandidate.decode s d).gauge.DeletedOmitted label key := by
  subst key
  intro deleted
  obtain ⟨c, hc⟩ := (gauge_deleted_iff d unique label id).mp deleted
  exact (metadataMismatchChecks_iff _).mp (checks c) ((gaugePartMetadata_iff s d label id c).mpr hc)

inductive OmissionReason (classes : ℕ) where
  | realLabel
  | planePair
  | planeOdd
  | gaugeDeleted (c : Fin classes)
  | axisStream

private def streamOnAxis : SkeletonKey → Prop
  | .stream p => p.1 = 0
  | _ => False

/-- The omission tag chooses which label, geometry or gauge facts must hold for the actual dictionary key. -/
def OmissionReason.Checks (s : TreeCandidate.Layout R) (d : TreeCandidate.Tables s)
    (label : ℤ × ℤ) (id : Fin s.keys) (imag : Bool) : OmissionReason s.gaugeClasses → Prop
  | .realLabel => label = 0 ∧ GaugeKey.keyMode (s.dictionary id) = some 0 ∧ imag = true
  | .planePair => label.1 = 2 * label.2 ∧ 1 ≤ label.2 ∧ GaugeKey.keyMode (s.dictionary id) = some label.1 ∧
      ((GaugeKey.planeSign (s.dictionary id) = some 1 ∧ imag = true) ∨
        (GaugeKey.planeSign (s.dictionary id) = some (-1) ∧ imag = false)) ∧
      GaugeKey.KeyInHalfPlane (s.dictionary id)
  | .planeOdd => label.1 = 0 ∧ GaugeKey.keyMode (s.dictionary id) = some 0 ∧
      GaugeKey.planeSign (s.dictionary id) = some (-1) ∧ GaugeKey.KeyInHalfPlane (s.dictionary id)
  | .gaugeDeleted c => MetadataEqualChecks (gaugePartMetadata s d label id c)
  | .axisStream => streamOnAxis (s.dictionary id)

theorem OmissionReason.partBound {s : TreeCandidate.Layout R} {d : TreeCandidate.Tables s}
    {label : ℤ × ℤ} {id : Fin s.keys} {imag : Bool} {reason : OmissionReason s.gaugeClasses}
    (checks : reason.Checks s d label id imag) :
    PartBound (TreeCandidate.decode s d) label (s.dictionary id) imag none := by
  change (TreeCandidate.decode s d).KeyPartOmitted label (s.dictionary id) imag ∨
    ∃ p : ℝ × ℝ, s.dictionary id = .stream p ∧ p.1 = 0
  cases reason with
  | realLabel => exact Or.inl (Or.inl checks)
  | planePair =>
    obtain ⟨harmonic, positive, mode, sign, inside⟩ := checks
    exact Or.inl (Or.inr (Or.inl ⟨⟨harmonic, positive, mode, sign⟩, inside⟩))
  | planeOdd =>
    obtain ⟨axial, mode, sign, inside⟩ := checks
    exact Or.inl (Or.inr (Or.inr (Or.inl ⟨⟨axial, mode, sign⟩, inside⟩)))
  | gaugeDeleted c =>
    have equal := (metadataEqualChecks_iff _).mp checks
    obtain ⟨sameLabel, sameId⟩ := (gaugePartMetadata_iff s d label id c).mp equal
    exact Or.inl (Or.inr (Or.inr (Or.inr ⟨c, Prod.ext sameLabel (congrArg s.dictionary sameId)⟩)))
  | axisStream =>
    change streamOnAxis (s.dictionary id) at checks
    generalize s.dictionary id = key at checks ⊢
    cases key <;> simp only [streamOnAxis] at checks
    exact Or.inr ⟨_, rfl, checks⟩

def PartMetadataChecks (s : TreeCandidate.Layout R) (d : TreeCandidate.Tables s)
    (label : ℤ × ℤ) (id : Fin s.keys) (imag : Bool) : Option (Fin s.slaved) → Prop
  | some a => PresentPartChecks s label id imag a
  | none => ∃ reason : OmissionReason s.gaugeClasses, reason.Checks s d label id imag

theorem partBound_of_metadata_checks {s : TreeCandidate.Layout R} {d : TreeCandidate.Tables s}
    {label : ℤ × ℤ} {id : Fin s.keys} {imag : Bool} {part : Option (Fin s.slaved)} {key : SkeletonKey}
    (checks : PartMetadataChecks s d label id imag part) (physical : s.dictionary id = key) :
    PartBound (TreeCandidate.decode s d) label key imag part := by
  subst key
  cases part with
  | some a => exact PresentPartChecks.keyVar checks d
  | none =>
    obtain ⟨reason, proof⟩ := checks
    exact OmissionReason.partBound proof

/-- Address a physical key by its exact dictionary entry before checking its slaved part. -/
def PartAtKey (s : TreeCandidate.Layout R) (d : TreeCandidate.Tables s)
    (label : ℤ × ℤ) (key : SkeletonKey) (imag : Bool) (part : Option (Fin s.slaved)) : Prop :=
  ∃ id : Fin s.keys, s.dictionary id = key ∧ PartMetadataChecks s d label id imag part

theorem PartAtKey.partBound {s : TreeCandidate.Layout R} {d : TreeCandidate.Tables s}
    {label : ℤ × ℤ} {key : SkeletonKey} {imag : Bool} {part : Option (Fin s.slaved)}
    (checks : PartAtKey s d label key imag part) : PartBound (TreeCandidate.decode s d) label key imag part := by
  obtain ⟨id, physical, metadata⟩ := checks
  exact partBound_of_metadata_checks metadata physical

def RetainedAtKey (s : TreeCandidate.Layout R) (d : TreeCandidate.Tables s)
    (label : ℤ × ℤ) (key : SkeletonKey) : Prop :=
  ∃ id : Fin s.keys, s.dictionary id = key ∧ GaugeRetainedChecks s d label id

theorem RetainedAtKey.retained {s : TreeCandidate.Layout R} {d : TreeCandidate.Tables s}
    {label : ℤ × ℤ} {key : SkeletonKey} (checks : RetainedAtKey s d label key)
    (unique : Function.Injective s.dictionary) : ¬ (TreeCandidate.decode s d).gauge.DeletedOmitted label key := by
  obtain ⟨id, physical, retained⟩ := checks
  exact gauge_retained_of_checks unique retained physical

end
end AlpogeBuckmaster.Translation.TreeRowReason
