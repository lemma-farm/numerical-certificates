import Certificate.ModeCoverLabels

namespace AlpogeBuckmaster.Translation.ModeCoverLabels

open Breakdown Breakdown.CertCell Breakdown.CertCell.TailBand
open PieceWeights

noncomputable section

def Layout.modes (s : Layout nE nM) (b : s.Bucket) : Set Label :=
  {ι | s.classify ι = b}

@[simp] theorem Layout.mem_modes (s : Layout nE nM) (b : s.Bucket) (ι : Label) :
    ι ∈ s.modes b ↔ s.classify ι = b := Iff.rfl

@[simp] theorem Layout.classify_exception (s : Layout nE nM) (ι : s.exceptions) :
    s.classify ι = .inl ι := dite_eq_left ι.property

@[simp] theorem Layout.mem_modes_exception (s : Layout nE nM) (ι : s.exceptions)
    (u : Label) : u ∈ s.modes (.inl ι) ↔ u = ι.val := by
  rw [Layout.mem_modes]
  constructor
  · intro h
    by_cases hu : u ∈ s.exceptions
    · rw [Layout.classify, dite_eq_left hu] at h
      exact congrArg Subtype.val (Sum.inl.inj h)
    · simp [Layout.classify, hu] at h
  · rintro rfl
    exact s.classify_exception ι

theorem Layout.mem_modes_tail (s : Layout nE nM) (axial : Bool) (ι : Label) :
    ι ∈ s.modes (.inr axial) ↔ ι ∉ s.exceptions ∧ (ι.1 == 0) = axial := by
  by_cases h : ι ∈ s.exceptions <;> simp [Layout.classify, h]

theorem Layout.extra_subset (s : Layout nE nM) : s.extra ⊆ s.exceptions :=
  fun _ h => Finset.mem_union_left _ h

theorem Layout.representative_classify_of_mem (s : Layout nE nM) (ι : Label)
    (h : ι ∈ s.exceptions) : s.representative (s.classify ι) = some ι := by
  rw [s.classify_exception ⟨ι,h⟩]
  rfl

theorem Layout.azimuth_eq_zero (s : Layout nE nM) (b : s.Bucket) (ι : Label)
    (hm : ι ∈ s.modes b) (hb : s.isAxial b = true) : labelAzimuth s.azimuth ι = 0 := by
  have h : ι.1 = 0 := by
    cases b with
    | inl u =>
      rw [(s.mem_modes_exception u ι).mp hm]
      exact beq_iff_eq.mp hb
    | inr axial =>
      exact beq_iff_eq.mp (((s.mem_modes_tail axial ι).mp hm).2.trans hb)
  simp [labelAzimuth, h]

def Layout.azimuthLow (s : Layout nE nM) : s.Bucket → ℝ
  | .inl ι => |(labelAzimuth s.azimuth ι : ℝ)|
  | .inr true => 0
  | .inr false => s.azimuth

theorem Layout.azimuthLow_le (s : Layout nE nM) (b : s.Bucket) (ι : Label)
    (hm : ι ∈ s.modes b) : s.azimuthLow b ≤ |(labelAzimuth s.azimuth ι : ℝ)| := by
  cases b with
  | inl u => rw [(s.mem_modes_exception u ι).mp hm]; rfl
  | inr axial =>
    cases axial with
    | false =>
      have hn : ι.1 ≠ 0 := by
        intro hz
        have ht := ((s.mem_modes_tail false ι).mp hm).2
        simp [hz] at ht
      have hi : (1 : ℤ) ≤ |ι.1| := by
        have := abs_pos.mpr hn
        omega
      have hr : (1 : ℝ) ≤ |(ι.1 : ℝ)| := by exact_mod_cast hi
      rw [Layout.azimuthLow, labelAzimuth, Int.cast_mul, Int.cast_natCast, abs_mul,
        abs_of_nonneg (show 0 ≤ (s.azimuth : ℝ) from Nat.cast_nonneg _)]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) hr
    | true => exact abs_nonneg _

private theorem inverseLabel_harmonic (mm : ℕ) (hmm : 0 < mm) (ι : Label) :
    inverseLabel mm (labelHarmonic mm ι) = ι := by
  have hn : (mm : ℤ) ≠ 0 := by exact_mod_cast hmm.ne'
  apply Prod.ext
  · exact Int.mul_ediv_cancel _ hn
  · change (2 * ι.2 - ι.1 + (ι.1 * (mm : ℤ)) / mm) / 2 = ι.2
    rw [Int.mul_ediv_cancel _ hn]
    omega

theorem Layout.classOf_harmonic (s : Layout nE nM) (hmm : 0 < s.azimuth)
    (classes : s.Bucket → C) (ι : Label) :
    s.classOf classes (labelHarmonic s.azimuth ι) = classes (s.classify ι) := by
  rw [Layout.classOf, inverseLabel_harmonic _ hmm]

private theorem Layout.harmonic_not_mem (s : Layout nE nM) (hmm : 0 < s.azimuth)
    {ι : Label} (hι : ι ∉ s.exceptions) :
    labelHarmonic s.azimuth ι ∉ s.harmonicExceptions := by
  intro h
  apply hι
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨_, h, inverseLabel_harmonic _ hmm _⟩

private theorem no_piece_sums (h : HarmonicBounds) (T : Finset Label) (ξ : Label)
    (hp : ξ ∉ T) (hn : -ξ ∉ T)
    (hfp : ∀ β ∈ h.harmonics, ξ + β ∉ T)
    (hfn : ∀ β ∈ h.harmonics, -ξ + β ∉ T)
    (amp : Label → Space → ℝ) (y : Space) :
    ¬ inPiece (↑T : Set Label) ξ ∧ inward h ↑T amp ξ y = 0 ∧ outward h ↑T amp ξ y = 0 := by
  classical
  have hforward (η : Label) (hf : ∀ β ∈ h.harmonics, η + β ∉ T) :
      fwdSum h ↑T amp η y = 0 := by
    apply Finset.sum_eq_zero
    intro β hβ
    exact ite_eq_right (hf β hβ)
  simp [inPiece, inward, outward, hp, hn, hforward ξ hfp, hforward (-ξ) hfn]

theorem Layout.tail_piece_sums (s : Layout nE nM) (hmm : 0 < s.azimuth)
    (h : HarmonicBounds) (hhar : h.harmonics ⊆ s.harmonics) (T : Finset Label)
    (hT : T ⊆ s.pieceSupport) {ι : Label} (hι : ι ∉ s.exceptions)
    (amp : Label → Space → ℝ) (y : Space) :
    let ξ := labelHarmonic s.azimuth ι
    ¬ inPiece (↑T : Set Label) ξ ∧ inward h ↑T amp ξ y = 0 ∧ outward h ↑T amp ξ y = 0 := by
  let ξ := labelHarmonic s.azimuth ι
  let shifts := (s.pieceSupport ×ˢ s.harmonics).image (fun p => p.1 - p.2)
  let support := s.pieceSupport ∪ shifts
  have hx : ξ ∉ support ∪ support.image Neg.neg := s.harmonic_not_mem hmm hι
  have hpos : ξ ∉ support := fun hmem => hx (Finset.mem_union_left _ hmem)
  have hneg : -ξ ∉ support := fun hmem =>
    hx (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-ξ,hmem,neg_neg ξ⟩))
  have hshift (η : Label) (hη : η ∉ support) (β : Label) (hβ : β ∈ h.harmonics) :
      η + β ∉ T := by
    intro ht
    apply hη
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(η + β, β), Finset.mem_product.mpr ⟨hT ht, hhar hβ⟩,
      add_sub_cancel_right η β⟩
  exact no_piece_sums h T ξ (fun hp => hpos (Finset.mem_union_left _ (hT hp)))
    (fun hn => hneg (Finset.mem_union_left _ (hT hn))) (hshift ξ hpos) (hshift (-ξ) hneg) amp y

private theorem Layout.eps_subset (s : Layout nE nM) (β : Fin nE) :
    s.eps β ⊆ s.pieceSupport :=
  fun _ h => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨β, Finset.mem_univ _, h⟩)

private theorem Layout.mu_subset (s : Layout nE nM) (β : Fin nM) :
    s.mu β ⊆ s.pieceSupport :=
  fun _ h => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨β, Finset.mem_univ _, h⟩)

def Layout.pieceBounds (s : Layout nE nM) (b : s.Bucket) (cls : C) (d : PieceData nE nM) :
    SetPieceBounds C nE nM where
  cls := cls
  azimuthLow := s.azimuthLow b
  epsMember i := (s.representative b).any (fun ι => signedMember (s.eps i) (labelHarmonic s.azimuth ι))
  muMember i := (s.representative b).any (fun ι => signedMember (s.mu i) (labelHarmonic s.azimuth ι))
  epsFreqLow := if (s.representative b).isSome then d.epsFreq else 0
  muFreqLow := if (s.representative b).isSome then d.muFreq else 0
  epsInward := if (s.representative b).isSome then d.epsInward else 0
  epsOutward := if (s.representative b).isSome then d.epsOutward else 0
  muInward := if (s.representative b).isSome then d.muInward else 0
  muOutward := if (s.representative b).isSome then d.muOutward else 0

/-- A branch with no exceptional label has no frequency or convolution tests.
The remaining inequalities are evaluated at a single label and every point of the condition. -/
structure PieceChecks (s : Layout nE nM) (ι : Label) (m : PieceWeights C nE nM)
    (P : ℝ) (h : HarmonicBounds) (Z : Set (ℝ × ℝ)) (d : PieceData nE nM) : Prop where
  eps_freq : ∀ β, signedMember (s.eps β) (labelHarmonic s.azimuth ι) = true →
    d.epsFreq β ≤ |frameFreq P (m.epsP β).frame (labelHarmonic s.azimuth ι)|
  mu_freq : ∀ β, signedMember (s.mu β) (labelHarmonic s.azimuth ι) = true →
    d.muFreq β ≤ |frameFreq P (m.muP β).frame (labelHarmonic s.azimuth ι)|
  eps_inward : ∀ p ∈ Z, ∀ β j,
    inward h (m.epsP β).modes (ampOf h j) (labelHarmonic s.azimuth ι) (planePoint p) ≤ d.epsInward β j p
  eps_outward : ∀ p ∈ Z, ∀ β j,
    outward h (m.epsP β).modes (ampOf h j) (labelHarmonic s.azimuth ι) (planePoint p) ≤ d.epsOutward β j p
  mu_inward : ∀ p ∈ Z, ∀ β j,
    inward h (m.muP β).modes (ampOf h j) (labelHarmonic s.azimuth ι) (planePoint p) ≤ d.muInward β j p
  mu_outward : ∀ p ∈ Z, ∀ β j,
    outward h (m.muP β).modes (ampOf h j) (labelHarmonic s.azimuth ι) (planePoint p) ≤ d.muOutward β j p

theorem Layout.isValidOn (s : Layout nE nM) (hmm : 0 < s.azimuth)
    (b : s.Bucket) (cls : s.Bucket → C) (d : PieceData nE nM)
    (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds)
    (Z : Set (ℝ × ℝ))
    (hcls : ∀ ι, m.classOf (labelHarmonic s.azimuth ι) = cls (s.classify ι))
    (heps : ∀ β, (m.epsP β).modes = ↑(s.eps β))
    (hmu : ∀ β, (m.muP β).modes = ↑(s.mu β))
    (hhar : h.harmonics ⊆ s.harmonics)
    (checks : ∀ ι, s.representative b = some ι → PieceChecks s ι m P h Z d) :
    (s.pieceBounds b (cls b) d).IsValidOn m P h s.azimuth (s.modes b) Z := by
  have hc (ι : Label) (hi : ι ∈ s.modes b) :
      m.classOf (labelHarmonic s.azimuth ι) = (s.pieceBounds b (cls b) d).cls := by
    rw [hcls ι, (s.mem_modes b ι).mp hi]
    rfl
  have ha (ι : Label) (hi : ι ∈ s.modes b) :
      (s.pieceBounds b (cls b) d).azimuthLow ≤ |(labelAzimuth s.azimuth ι : ℝ)| :=
    s.azimuthLow_le b ι hi
  cases b with
  | inl u =>
    have hchecks := checks u rfl
    refine ⟨hc,ha, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      intro ι hι
      rw [(s.mem_modes_exception u ι).mp hι]
    · intro β
      simp [Layout.pieceBounds, Layout.representative, heps, inPiece, signedMember]
    · intro β
      simp [Layout.pieceBounds, Layout.representative, hmu, inPiece, signedMember]
    · exact hchecks.eps_freq
    · exact hchecks.mu_freq
    · exact hchecks.eps_inward
    · exact hchecks.eps_outward
    · exact hchecks.mu_inward
    · exact hchecks.mu_outward
  | inr axial =>
    have eps (ι : Label) (hι : ι ∈ s.modes (.inr axial)) (β : Fin nE) (j : Fin 4) (y : Space) :=
      s.tail_piece_sums hmm h hhar _ (s.eps_subset β) ((s.mem_modes_tail axial ι).mp hι).1 (ampOf h j) y
    have mu (ι : Label) (hι : ι ∈ s.modes (.inr axial)) (β : Fin nM) (j : Fin 4) (y : Space) :=
      s.tail_piece_sums hmm h hhar _ (s.mu_subset β) ((s.mem_modes_tail axial ι).mp hι).1 (ampOf h j) y
    refine ⟨hc,ha, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ι hi β
      simp [Layout.pieceBounds, Layout.representative, heps, (eps ι hi β 0 0).1]
    · intro ι hi β
      simp [Layout.pieceBounds, Layout.representative, hmu, (mu ι hi β 0 0).1]
    · simp [Layout.pieceBounds, Layout.representative]
    · simp [Layout.pieceBounds, Layout.representative]
    · intro ι hi p _ β j
      simp [Layout.pieceBounds, Layout.representative, heps, (eps ι hi β j (planePoint p)).2.1]
    · intro ι hi p _ β j
      simp [Layout.pieceBounds, Layout.representative, heps, (eps ι hi β j (planePoint p)).2.2]
    · intro ι hi p _ β j
      simp [Layout.pieceBounds, Layout.representative, hmu, (mu ι hi β j (planePoint p)).2.1]
    · intro ι hi p _ β j
      simp [Layout.pieceBounds, Layout.representative, hmu, (mu ι hi β j (planePoint p)).2.2]

end

end AlpogeBuckmaster.Translation.ModeCoverLabels
