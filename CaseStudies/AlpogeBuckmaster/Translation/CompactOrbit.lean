import PaperDefinitions

namespace AlpogeBuckmaster.Translation.ProfileField
open Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellCert.GivenFields (Spline)
noncomputable section

/-- The two support facts needed for each active component of a key. -/
def SplineSupport (edge : ℝ) (S : Spline) : Prop :=
  edge ∈ S.mesh.tBreaks ∧ S.VanishesFrom edge

/-- Select the two amplitudes used by the key vector. The axisymmetric
formula also has a separate, spatially noncompact coefficient. -/
def KeySupport (edge : ℝ) (azimuth : ℤ) (A : KeyAmp) : Prop :=
  if azimuth = 0 then SplineSupport edge A.stream ∧ SplineSupport edge A.swirl ∧ A.axisCoef = 0
  else SplineSupport edge A.radial ∧ SplineSupport edge A.polar

private theorem support_conj {edge S} (h : SplineSupport edge S) : SplineSupport edge S.conj := by
  refine ⟨h.1,fun i j test => ?_⟩
  simp [Spline.conj,h.2 i j test]

private theorem support_reflect {edge S} (odd : Bool) (h : SplineSupport edge S) :
    SplineSupport edge (reflectSpline odd S) := by
  refine ⟨h.1,fun i j test => ?_⟩
  simp [reflectSpline,h.2 i _ test,reflectPoly]

private theorem key_conj {e a A} (h : KeySupport e a A) : KeySupport e (-a) A.conj := by
  by_cases ax : a=0
  · simp only [KeySupport,ax,neg_zero,ite_true] at h ⊢
    exact ⟨support_conj h.1,support_conj h.2.1,by simp [KeyAmp.conj,h.2.2]⟩
  · simp only [KeySupport,ax,neg_eq_zero,ite_false] at h ⊢
    exact ⟨support_conj h.1,support_conj h.2⟩

private theorem key_reflect {e a A} (h : KeySupport e a A) : KeySupport e (-a) A.reflect := by
  by_cases ax : a=0
  · simp only [KeySupport,ax,neg_zero,ite_true] at h ⊢
    exact ⟨support_reflect true h.1,support_reflect true h.2.1,h.2.2⟩
  · simp only [KeySupport,ax,neg_eq_zero,ite_false] at h ⊢
    exact ⟨support_reflect false h.1,support_reflect true h.2⟩

private theorem key_involutions (k : FieldKey) :
    k.negKey.negKey = k ∧ k.flipKey.flipKey = k ∧ k.flipKey.negKey.flipKey.negKey = k := by
  rcases k with ⟨⟨a,b⟩,j⟩
  simp [FieldKey.negKey,FieldKey.flipKey,labelFlip]

private theorem in_representatives {keys : Finset FieldKey} {k : FieldKey} (h : k ∈ orbitClosure keys) :
    k ∈ keys ∨ k.negKey ∈ keys ∨ k.flipKey ∈ keys ∨ k.flipKey.negKey ∈ keys := by
  simp only [orbitClosure,Finset.mem_union,Finset.mem_image] at h
  rcases h with ((rep | ⟨u,rep,rfl⟩) | ⟨u,rep,rfl⟩) | ⟨u,rep,rfl⟩
  · exact Or.inl rep
  · exact Or.inr (Or.inl ((key_involutions u).1.symm ▸ rep))
  · exact Or.inr (Or.inr (Or.inl ((key_involutions u).2.1.symm ▸ rep)))
  · exact Or.inr (Or.inr (Or.inr ((key_involutions u).2.2.symm ▸ rep)))

/-- It suffices to check the active components and axis coefficient on the
finite representative list. The paper's whole orbit closure inherits the
same physical break and the same polynomial support on natural cell indices. -/
theorem model_keySupport (J : GivenJetData) (edge : ℝ)
    (reps : ∀ k ∈ J.keys, KeySupport edge k.label.1 (J.data k).toAmp)
    (k : FieldKey) (mem : k ∈ J.model.keys) : KeySupport edge k.label.1 (J.model.amp k) := by
  change KeySupport _ _ (closureAmp _ _ _)
  unfold closureAmp
  split_ifs with rep neg flip
  · exact reps k rep
  · simpa [FieldKey.negKey] using key_conj (reps _ neg)
  · simpa [FieldKey.flipKey,labelFlip] using key_reflect (reps _ flip)
  · obtain h | h | h | h := in_representatives mem
    · contradiction
    · contradiction
    · contradiction
    · simpa [FieldKey.negKey,FieldKey.flipKey,labelFlip] using key_reflect (key_conj (reps _ h))

/-- Assemble the two original compactness predicates. The separate
field regularity premise is the authors' full `IsTimeFieldData`. -/
theorem model_compact (J : GivenJetData) (edge : ℝ) (lt : edge < 1)
    (field : IsTimeFieldData J.model)
    (reps : ∀ k ∈ J.keys, KeySupport edge k.label.1 (J.data k).toAmp) :
    IsCompactTimeFieldData edge J.model ∧ HasEdgeBreak edge J.model := by
  have nonaxis (k : FieldKey) (mem : k ∈ J.model.keys) (h : k.label.1 ≠ 0) :
      SplineSupport edge (J.model.amp k).radial ∧ SplineSupport edge (J.model.amp k).polar := by
    simpa only [KeySupport,ite_eq_right h] using model_keySupport J edge reps k mem
  have axis (k : FieldKey) (mem : k ∈ J.model.keys) (h : k.label.1 = 0) :
      SplineSupport edge (J.model.amp k).stream ∧ SplineSupport edge (J.model.amp k).swirl ∧
        (J.model.amp k).axisCoef = 0 := by
    simpa only [KeySupport,ite_eq_left h] using model_keySupport J edge reps k mem
  refine ⟨⟨field,lt,?_,?_,?_,?_,?_⟩,?_⟩
  · intro k mem h
    exact ⟨(nonaxis k mem h).1.2,(nonaxis k mem h).2.2⟩
  · intro k mem h
    exact ⟨(axis k mem h).1.2,(axis k mem h).2.1.2⟩
  · intro k mem h
    exact ⟨⟨edge,(nonaxis k mem h).1.1,le_rfl,lt⟩,⟨edge,(nonaxis k mem h).2.1,le_rfl,lt⟩⟩
  · intro k mem h
    exact ⟨⟨edge,(axis k mem h).1.1,le_rfl,lt⟩,⟨edge,(axis k mem h).2.1.1,le_rfl,lt⟩⟩
  · exact fun k mem h => (axis k mem h).2.2
  · exact fun k mem => ⟨fun h => ⟨(nonaxis k mem h).1.1,(nonaxis k mem h).2.1⟩,
      fun h => ⟨(axis k mem h).1.1,(axis k mem h).2.1.1⟩⟩

end
end AlpogeBuckmaster.Translation.ProfileField
