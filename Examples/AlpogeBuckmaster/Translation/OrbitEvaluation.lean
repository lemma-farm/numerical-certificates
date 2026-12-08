import Translation.FieldKeys

namespace AlpogeBuckmaster.Translation.ProfileField
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
noncomputable section

/-- The distinct paper keys represented by one declared key. -/
def keyOrbit (k : FieldKey) : Finset FieldKey :=
  {k, k.negKey, k.flipKey, k.flipKey.negKey}

private theorem mem_keyOrbit {k u : FieldKey} :
    u ∈ keyOrbit k ↔ u = k ∨ u = k.negKey ∨ u = k.flipKey ∨ u = k.flipKey.negKey := by
  simp [keyOrbit]

private theorem neg_neg_key (k : FieldKey) : k.negKey.negKey = k := by
  obtain ⟨⟨a,b⟩,j⟩ := k
  simp [FieldKey.negKey]

private theorem flip_flip_key (k : FieldKey) : k.flipKey.flipKey = k := by
  obtain ⟨⟨a,b⟩,j⟩ := k
  simp [FieldKey.flipKey,labelFlip]

private theorem neg_flip_key (k : FieldKey) : k.negKey.flipKey = k.flipKey.negKey := by
  obtain ⟨⟨a,b⟩,j⟩ := k
  simp [FieldKey.negKey,FieldKey.flipKey,labelFlip,sub_eq_add_neg,add_comm]

private theorem keyOrbit_eq_of_mem {k u : FieldKey} (h : u ∈ keyOrbit k) :
    keyOrbit u = keyOrbit k := by
  have n (k : FieldKey) : keyOrbit k.negKey = keyOrbit k := by
    ext x
    simp only [mem_keyOrbit, neg_flip_key, neg_neg_key]
    tauto
  have f (k : FieldKey) : keyOrbit k.flipKey = keyOrbit k := by
    ext x
    simp only [mem_keyOrbit, flip_flip_key]
    tauto
  obtain rfl | rfl | rfl | rfl := mem_keyOrbit.mp h
  · rfl
  · exact n k
  · exact f k
  · exact (n k.flipKey).trans (f k)

theorem orbitClosure_biUnion (S : Finset FieldKey) :
    orbitClosure S = S.biUnion keyOrbit := by
  ext k
  constructor
  · simp only [orbitClosure, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, mem_keyOrbit]
    rintro (((h | ⟨u,hu,rfl⟩) | ⟨u,hu,rfl⟩) | ⟨u,hu,rfl⟩)
    · exact ⟨k,h,Or.inl rfl⟩
    · exact ⟨u,hu,Or.inr (Or.inl rfl)⟩
    · exact ⟨u,hu,Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨u,hu,Or.inr (Or.inr (Or.inr rfl))⟩
  · simp only [orbitClosure, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, mem_keyOrbit]
    rintro ⟨u,hu,rfl | rfl | rfl | rfl⟩ <;> aesop

theorem keyOrbit_disjoint {S : Finset FieldKey}
    (one : ∀ k ∈ S, ∀ u ∈ S, (u = k.negKey ∨ u = k.flipKey ∨ u = k.flipKey.negKey) → u = k) :
    (S : Set FieldKey).PairwiseDisjoint keyOrbit := by
  intro k hk u hu ne
  change Disjoint (keyOrbit k) (keyOrbit u)
  rw [Finset.disjoint_left]
  intro v hkv huv
  have equal := (keyOrbit_eq_of_mem huv).symm.trans (keyOrbit_eq_of_mem hkv)
  have h : u ∈ keyOrbit k := equal ▸ (mem_keyOrbit.mpr (Or.inl rfl))
  rcases mem_keyOrbit.mp h with e | e
  · exact ne e.symm
  · exact ne (one k hk u hu e).symm

private theorem axis_flip (k : FieldKey) (h : k.label.1 = 0) : k.flipKey = k := by
  obtain ⟨⟨a,b⟩,j⟩ := k
  change a = 0 at h
  subst a
  simp [FieldKey.flipKey,labelFlip]

private theorem axis_neg_iff (k : FieldKey) (h : k.label.1 = 0) :
    k.negKey = k ↔ k.label.2 = 0 ∧ k.phaseIndex = 0 := by
  obtain ⟨⟨a,b⟩,j⟩ := k
  change a = 0 at h
  subst a
  simp [FieldKey.negKey, neg_eq_self]

private theorem nonaxis_flip_neg_iff (k : FieldKey) :
    k.flipKey.negKey = k ↔ 2*k.label.2 = k.label.1 ∧ k.phaseIndex = 0 := by
  obtain ⟨⟨a,b⟩,j⟩ := k
  simp [FieldKey.flipKey, FieldKey.negKey, labelFlip, neg_eq_self]
  omega

private theorem nonaxis_neg (k : FieldKey) (h : k.label.1 ≠ 0) : k.negKey ≠ k := by
  intro e
  have e' := congrArg (fun k : FieldKey => k.label.1) e
  change -k.label.1 = k.label.1 at e'
  omega

private theorem nonaxis_flip (k : FieldKey) (h : k.label.1 ≠ 0) : k.flipKey ≠ k := by
  intro e
  have e' := congrArg (fun k : FieldKey => k.label.1) e
  change -k.label.1 = k.label.1 at e'
  omega

/-- Each conjugate pair has twice the real part of its representative.
An axis key fixed by negation occurs once, and the nonaxis fixed case has
only one conjugate pair. -/
theorem sum_keyOrbit (k : FieldKey) (F : FieldKey → ℝ)
    (neg : ∀ u ∈ keyOrbit k, F u.negKey = F u) :
    (∑ u ∈ keyOrbit k, F u) =
      if k.label.1 = 0 then
        if k.label.2 = 0 ∧ k.phaseIndex = 0 then F k else 2 * F k
      else
        if 2*k.label.2 = k.label.1 ∧ k.phaseIndex = 0 then 2 * F k
        else 2 * (F k + F k.flipKey) := by
  have n := neg k (mem_keyOrbit.mpr (Or.inl rfl))
  have nf := neg k.flipKey (mem_keyOrbit.mpr (Or.inr (Or.inr (Or.inl rfl))))
  by_cases a : k.label.1 = 0
  · rw [ite_eq_left a]
    by_cases fixed : k.label.2 = 0 ∧ k.phaseIndex = 0
    · simp [keyOrbit,axis_flip k a,(axis_neg_iff k a).mpr fixed,fixed]
    · have ne : k.negKey ≠ k := (axis_neg_iff k a).not.mpr fixed
      have orbit_eq : keyOrbit k = ({k, k.negKey} : Finset _) := by
        ext u
        simp only [mem_keyOrbit,axis_flip k a,Finset.mem_insert,Finset.mem_singleton]
        tauto
      rw [ite_eq_right fixed, orbit_eq, Finset.sum_insert (by simpa using ne.symm),
        Finset.sum_singleton,n]
      ring
  · rw [ite_eq_right a]
    have hn := nonaxis_neg k a
    have hf := nonaxis_flip k a
    have hfn : k.flipKey.negKey ≠ k.flipKey := nonaxis_neg _ (by
      change -k.label.1 ≠ 0
      simpa using a)
    by_cases fixed : 2*k.label.2 = k.label.1 ∧ k.phaseIndex = 0
    · have e := (nonaxis_flip_neg_iff k).mpr fixed
      have e' : k.flipKey = k.negKey := by
        simpa only [neg_neg_key] using congrArg FieldKey.negKey e
      have orbit_eq : keyOrbit k = ({k, k.negKey} : Finset _) := by
        ext u
        simp only [mem_keyOrbit,e',neg_neg_key,Finset.mem_insert,Finset.mem_singleton]
        tauto
      rw [ite_eq_left fixed, orbit_eq, Finset.sum_insert (by simpa using hn.symm),
        Finset.sum_singleton,n]
      ring
    · have e : k.flipKey.negKey ≠ k := (nonaxis_flip_neg_iff k).not.mpr fixed
      have e' : k.flipKey ≠ k.negKey := by
        intro same
        exact e (by rw [same,neg_neg_key])
      have e'' : k.flipKey.negKey ≠ k.negKey := by
        intro same
        exact hf (by rw [← neg_neg_key k.flipKey,same,neg_neg_key])
      have h1 : k ∉ ({k.negKey,k.flipKey,k.flipKey.negKey} : Finset _) := by
        simp [hn.symm,hf.symm,e.symm]
      have h2 : k.negKey ∉ ({k.flipKey,k.flipKey.negKey} : Finset _) := by
        simp [e'.symm,e''.symm]
      have h3 : k.flipKey ∉ ({k.flipKey.negKey} : Finset _) := by
        simpa using hfn.symm
      rw [ite_eq_right fixed, keyOrbit, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
        Finset.sum_singleton,n,nf]
      ring

/-- Passing to real components commutes with partitioning the paper's
closure sum into the orbits of its declared representatives. -/
theorem shapeInfoField_sum_keyOrbit (J : GivenJetData) (P : ShapeParams) (σ : ℝ) (y : Space) (i : Fin 3)
    (one : ∀ k ∈ J.keys, ∀ u ∈ J.keys,
      (u = k.negKey ∨ u = k.flipKey ∨ u = k.flipKey.negKey) → u = k) :
    shapeInfoField P J.model σ y i =
      ∑ k ∈ J.keys, ∑ u ∈ keyOrbit k, (keyVector P u (J.model.amp u) σ y i).re := by
  change ((∑ u ∈ orbitClosure J.keys, keyVector P u (J.model.amp u) σ y) i).re = _
  rw [orbitClosure_biUnion, Finset.sum_biUnion (keyOrbit_disjoint one)]
  simp only [Finset.sum_apply, Complex.re_sum]

theorem model_amp_repr (J : GivenJetData) (k : FieldKey) (h : k ∈ J.keys) :
    J.model.amp k = (J.data k).toAmp := by
  simp [GivenJetData.model,closureData,closureAmp,h]

/-- A coordinate description of the paper's half turn around the first axis. -/
theorem flipPoint_apply (y : Space) (i : Fin 3) : flipPoint y i = frameSign i * y i := by
  fin_cases i <;> simp [flipPoint,frameSign,unitVector]

theorem flipPoint_involutive : Function.Involutive flipPoint := by
  intro y
  ext i
  change flipPoint (flipPoint y) i = y i
  rw [flipPoint_apply,flipPoint_apply,← mul_assoc]
  have sign_sq : frameSign i * frameSign i = 1 := by
    by_cases hi : i = 0 <;> norm_num [frameSign,hi]
  rw [sign_sq,one_mul]

end
end AlpogeBuckmaster.Translation.ProfileField
