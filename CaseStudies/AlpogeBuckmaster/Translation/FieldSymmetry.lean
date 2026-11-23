import Translation.FieldClasses
import Translation.JetReflection
import Auxiliary.ShiftMesh

namespace AlpogeBuckmaster.Translation.ProfileKey
open NumericalCertificates RealNode Breakdown.CertCell.GivenShape
noncomputable section

attribute [local irreducible] Region.Mem

private theorem stream_sym (t x : JetSpline.Axis) (realCoef : Bool) (v : Tensor (JetSpline.Data t x))
    (h : ∀ ε : ℝ, 0 < ε → (streamRules t x realCoef).conclusion.Mem v (.cons (fun _ => ε) .nil)) :
    let H := JetSpline.decode t x v
    IsSymmetricAxis H.xAxis ∧ H.IsReflectFixed true := by
  apply JetSpline.reflection_conditions t x true false v
  intro ε he
  have pass := h ε he
  cases realCoef <;> simp only [streamRules,Bool.false_eq_true,↓reduceIte,Region.inter_mem] at pass <;>
    exact pass.1

private theorem axis_sym (s : Layout) (d : ℕ) (l j : ℤ) (whole : Bool) (ht hx)
    (w : (axisCertificate s d l j whole ht hx).witness) :
    let R := JetSpline.decode s.radialT s.radialX (block w.val (radial s) _)
    let P := JetSpline.decode s.polarT s.polarX (block w.val (polar s) _)
    (IsSymmetricAxis R.xAxis ∧ R.IsReflectFixed true) ∧
      (IsSymmetricAxis P.xAxis ∧ P.IsReflectFixed true) := by
  have pass (ε : ℝ) (he : 0 < ε) := w.property (.cons (fun _ => ε) .nil)
    (by unfold Region.Mem; exact ⟨fun _ => he,trivial⟩)
  simp only [axisCertificate,Region.inter_mem] at pass
  exact ⟨stream_sym _ _ _ _ (fun ε he => block_pass _ _ _ _ (pass ε he).2.2.1),
    stream_sym _ _ _ _ (fun ε he => block_pass _ _ _ _ (pass ε he).2.2.2)⟩

private theorem stream_start (t x : JetSpline.Axis) (realCoef : Bool) (v : Tensor (JetSpline.Data t x))
    (h : ∀ ε : ℝ, 0 < ε → (streamRules t x realCoef).conclusion.Mem v (.cons (fun _ => ε) .nil)) :
    (JetSpline.decode t x v).VanishesAtStart := by
  apply JetSpline.vanishesAtStart_of_checks
  intro ε he
  have pass := h ε he
  cases realCoef with
  | false =>
    simp only [streamRules, Bool.false_eq_true, ↓reduceIte, Region.inter_mem] at pass
    have values := pass.2
    unfold Region.Mem at values
    rw [TensorMap.pipeMaps_eval] at values
    exact values.1
  | true =>
    simp only [streamRules, ↓reduceIte, Region.inter_mem] at pass
    have values := pass.2
    unfold Region.Mem at values
    exact values.1

private theorem axis_start (s : Layout) (d : ℕ) (l j : ℤ) (whole : Bool) (ht hx)
    (w : (axisCertificate s d l j whole ht hx).witness) :
    (JetSpline.decode s.radialT s.radialX (block w.val (radial s) _)).VanishesAtStart ∧
    (JetSpline.decode s.polarT s.polarX (block w.val (polar s) _)).VanishesAtStart := by
  have pass (ε : ℝ) (he : 0 < ε) := w.property (.cons (fun _ => ε) .nil)
    (by unfold Region.Mem; exact ⟨fun _ => he,trivial⟩)
  simp only [axisCertificate, Region.inter_mem] at pass
  exact ⟨stream_start _ _ _ _ (fun ε he => block_pass _ _ _ _ (pass ε he).2.2.1),
    stream_start _ _ _ _ (fun ε he => block_pass _ _ _ _ (pass ε he).2.2.2)⟩

private theorem stream_real (t x : JetSpline.Axis) (v : Tensor (JetSpline.Data t x))
    (h : ∀ ε : ℝ, 0 < ε → (streamRules t x true).conclusion.Mem v (.cons (fun _ => ε) .nil)) :
    (JetSpline.decode t x v).HasRealCoef := by
  apply JetSpline.hasRealCoef_of_checks
  intro ε he
  have pass := h ε he
  simp only [streamRules, ↓reduceIte, Region.inter_mem] at pass
  have values := pass.2
  unfold Region.Mem at values
  exact values.2.1

private theorem axis_real (s : Layout) (d : ℕ) (whole : Bool) (ht hx)
    (w : (axisCertificate s d 0 0 whole ht hx).witness) :
    (JetSpline.decode s.radialT s.radialX (block w.val (radial s) _)).HasRealCoef ∧
    (JetSpline.decode s.polarT s.polarX (block w.val (polar s) _)).HasRealCoef := by
  have pass (ε : ℝ) (he : 0 < ε) := w.property (.cons (fun _ => ε) .nil)
    (by unfold Region.Mem; exact ⟨fun _ => he,trivial⟩)
  simp only [axisCertificate, Region.inter_mem] at pass
  exact ⟨stream_real _ _ _ (fun ε he => block_pass _ _ _ _ (pass ε he).2.2.1),
    stream_real _ _ _ (fun ε he => block_pass _ _ _ _ (pass ε he).2.2.2)⟩

private theorem conj_sym (s : Layout) (k : Key) (hm hr hp)
    (w : (nonaxisCertificate s k hm hr hp).witness) (fixed : 2*k.timeLabel=k.azimuth ∧ k.phaseIndex=0) :
    let R := JetSpline.decode s.radialT s.radialX (block w.val (radial s) _)
    let P := JetSpline.decode s.polarT s.polarX (block w.val (polar s) _)
    (IsSymmetricAxis R.xAxis ∧ R.IsConjReflectFixed false) ∧
      (IsSymmetricAxis P.xAxis ∧ P.IsConjReflectFixed true) := by
  obtain ⟨v,ok⟩ := w
  dsimp only [nonaxisCertificate] at ok
  rw [ite_eq_left fixed] at ok
  have pass (ε : ℝ) (he : 0 < ε) := ok (.cons (fun _ => ε) .nil)
    (by unfold Region.Mem; exact ⟨fun _ => he,trivial⟩)
  simp only [Region.inter_mem] at pass
  exact ⟨JetSpline.reflection_conditions _ _ false true _
      (fun ε he => block_pass _ _ _ _ (pass ε he).2.1),
    JetSpline.reflection_conditions _ _ true true _
      (fun ε he => block_pass _ _ _ _ (pass ε he).2.2)⟩

/-- The extra complex axis coefficient of a self-negative key has zero imaginary part. -/
private theorem axis_im_zero (s : Layout) (d : ℕ) (whole : Bool) (ht hx)
    (w : (axisCertificate s d 0 0 whole ht hx).witness) :
    ShiftEnclosure.packedEntry w.val (Data s).shape.head! 1 = 0 := by
  let a := (Data s).shape.head!
  let im := (ShiftEnclosure.readAt (.here : Slot [AxisData s d] _) (a+1)).eval (.cons w.val .nil)
  have valIm (u : Coord []) : im u = ShiftEnclosure.packedEntry w.val a 1 := by
    simpa only [im,Tuple.get,ShiftEnclosure.packedEntry,Nat.zero_add] using
      ShiftEnclosure.readAt_eval (.here : Slot [AxisData s d] _) (a+1) (.cons w.val .nil) u
  by_contra hne
  let ε := |ShiftEnclosure.packedEntry w.val a 1|
  have he : 0 < ε := abs_pos.mpr hne
  have pass := w.property (.cons (fun _ => ε) .nil) (by unfold Region.Mem; exact ⟨fun _ => he,trivial⟩)
  simp only [axisCertificate,Region.inter_mem] at pass
  have ex := pass.1
  unfold Region.Mem at ex
  have h := ex.2.2.1 (fun i => Fin.elim0 i)
  change 0 < ∑ u : Coord [], ∑ _ : Coord [], (ε-Real.sqrt ((im u)^2)) at h
  simp [valIm,Real.sqrt_sq_eq_abs,ε,Coord] at h

end
end AlpogeBuckmaster.Translation.ProfileKey

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates Breakdown.CertCell.GivenShape
noncomputable section

/-- Reflection of both the knots and the coefficients at the actual field lookup. -/
theorem givenJets_reflection (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (k : FieldKey) (hk : k ∈ (givenJets c rs w.val).keys) :
    let J := (givenJets c rs w.val).data k
    (k.label.1 = 0 → (IsSymmetricAxis J.stream.xAxis ∧ J.stream.IsReflectFixed true) ∧
      (IsSymmetricAxis J.swirl.xAxis ∧ J.swirl.IsReflectFixed true)) ∧
    (k.label.1 ≠ 0 → k.flipKey.negKey = k →
      (IsSymmetricAxis J.radial.xAxis ∧ J.radial.IsConjReflectFixed false) ∧
      (IsSymmetricAxis J.polar.xAxis ∧ J.polar.IsConjReflectFixed true)) := by
  simp only [givenJets_keys,List.mem_toFinset,List.mem_map] at hk
  obtain ⟨r,member,rfl⟩ := hk
  obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp member
  dsimp only
  rw [givenJets_at]
  cases r with
  | axis g high l j ht hx =>
    exact ⟨fun _ => ProfileKey.axis_sym (layout c g) c.originDegree l j c.wholeOrigin ht hx
      (memberWitness c pre _ post w),fun h => (h rfl).elim⟩
  | nonaxis g k hm hr hp =>
    refine ⟨fun h => (hm h).elim,fun _ fixed => ?_⟩
    have time := congrArg (fun q : FieldKey => q.label.2) fixed
    have phase := congrArg FieldKey.phaseIndex fixed
    change -(k.timeLabel-k.azimuth)=k.timeLabel at time
    change -k.phaseIndex=k.phaseIndex at phase
    exact ProfileKey.conj_sym (layout c g) k hm hr hp (memberWitness c pre _ post w) (by omega)

/-- Knot reversal for the two axis splines and for the two nonaxis splines
when conjugate reflection fixes the key, on the paper's actual lookup. -/
theorem givenJets_symmetric_axes (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (k : FieldKey) (hk : k ∈ (givenJets c rs w.val).keys) :
    let J := (givenJets c rs w.val).data k
    (k.label.1 = 0 → IsSymmetricAxis J.stream.xAxis ∧ IsSymmetricAxis J.swirl.xAxis) ∧
    (k.label.1 ≠ 0 → k.flipKey.negKey = k →
      IsSymmetricAxis J.radial.xAxis ∧ IsSymmetricAxis J.polar.xAxis) := by
  have h := givenJets_reflection c rs w k hk
  exact ⟨fun h₀ => ⟨(h.1 h₀).1.1,(h.1 h₀).2.1⟩,
    fun h₁ fixed => ⟨(h.2 h₁ fixed).1.1,(h.2 h₁ fixed).2.1⟩⟩

/-- The `typeTwo_start` field of `IsGivenJetData` for the actual key lookup
and the two coefficient blocks of this witness. -/
theorem givenJets_typeTwo_start (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (k : FieldKey) (hk : k ∈ (givenJets c rs w.val).keys) (axis : k.label.1 = 0) :
    let J := (givenJets c rs w.val).data k
    J.stream.VanishesAtStart ∧ J.swirl.VanishesAtStart := by
  simp only [givenJets_keys, List.mem_toFinset, List.mem_map] at hk
  obtain ⟨r,member,rfl⟩ := hk
  obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp member
  dsimp only
  rw [givenJets_at]
  cases r with
  | nonaxis g k hm hr hp => exact (hm axis).elim
  | axis g high l j ht hx =>
    exact ProfileKey.axis_start (layout c g) c.originDegree l j c.wholeOrigin ht hx
      (memberWitness c pre _ post w)

/-- Reality of the extra axis coefficient in the paper's self-conjugacy condition. -/
theorem givenJets_axisCoef_conj (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (k : FieldKey) (hk : k ∈ (givenJets c rs w.val).keys) (self : k.negKey = k) :
    let a := ((givenJets c rs w.val).data k).axisCoef
    starRingEnd ℂ a = a := by
  simp only [givenJets_keys,List.mem_toFinset,List.mem_map] at hk
  obtain ⟨r,member,rfl⟩ := hk
  obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp member
  dsimp only
  rw [givenJets_at]
  cases r with
  | nonaxis => exact map_zero _
  | axis g high l j ht hx =>
    have hl := congrArg (fun q : FieldKey => q.label.2) self
    have hj := congrArg FieldKey.phaseIndex self
    change -l=l at hl
    change -j=j at hj
    obtain rfl : l=0 := by omega
    obtain rfl : j=0 := by omega
    have im := ProfileKey.axis_im_zero (layout c g) c.originDegree c.wholeOrigin ht hx
      (memberWitness c pre (.axis g high 0 0 ht hx) post w)
    apply Complex.ext
    · rfl
    · change -_ = _
      rw [show ((Member.axis g high 0 0 ht hx).paperJets c
        (memberWitness c pre _ post w).val).axisCoef.im = 0 from im,neg_zero]

/-- The three requirements of `IsGivenJetData.self_conj` for every fixed
representative of the shared field witness. -/
theorem givenJets_self_conj (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (k : FieldKey) (hk : k ∈ (givenJets c rs w.val).keys) (self : k.negKey = k) :
    let J := (givenJets c rs w.val).data k
    J.stream.HasRealCoef ∧ J.swirl.HasRealCoef ∧ starRingEnd ℂ J.axisCoef = J.axisCoef := by
  have ha := givenJets_axisCoef_conj c rs w k hk self
  suffices jets : ((givenJets c rs w.val).data k).stream.HasRealCoef ∧
      ((givenJets c rs w.val).data k).swirl.HasRealCoef from ⟨jets.1, jets.2, ha⟩
  simp only [givenJets_keys, List.mem_toFinset, List.mem_map] at hk
  obtain ⟨r,member,rfl⟩ := hk
  obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp member
  rw [givenJets_at]
  cases r with
  | nonaxis g k hm hr hp =>
    have az := congrArg (fun q : FieldKey => q.label.1) self
    change -k.azimuth = k.azimuth at az
    exact (hm (by omega)).elim
  | axis g high l j ht hx =>
    have time := congrArg (fun q : FieldKey => q.label.2) self
    have phase := congrArg FieldKey.phaseIndex self
    change -l = l at time
    change -j = j at phase
    obtain rfl : l = 0 := by omega
    obtain rfl : j = 0 := by omega
    exact ProfileKey.axis_real (layout c g) c.originDegree c.wholeOrigin ht hx
      (memberWitness c pre _ post w)

/-- All twelve requirements of the authors' jet-data record follow from one
profile-field witness, with the same finite key set and coefficient blocks. -/
theorem isGivenJetData_of_witness (c : Chart) (rs : List Member) (w : (certificate c rs).witness) :
    IsGivenJetData (givenJets c rs w.val) where
  one_per_orbit := givenJets_one_per_orbit c rs w
  radial_class k hk hn := ((givenJets_classes c rs w k hk).1 hn).1
  polar_class k hk hn := ((givenJets_classes c rs w k hk).1 hn).2
  stream_class k hk h := ((givenJets_classes c rs w k hk).2 h).1
  swirl_class k hk h := ((givenJets_classes c rs w k hk).2 h).2
  lowOrder_ge k hk := (givenJets_orders c rs w.val k hk).1
  highOrder_pos k hk := (givenJets_orders c rs w.val k hk).2
  typeTwo_symmetric k hk := (givenJets_symmetric_axes c rs w k hk).1
  typeTwo_odd k hk h :=
    let refl := (givenJets_reflection c rs w k hk).1 h
    ⟨refl.1.2,refl.2.2⟩
  typeTwo_start := givenJets_typeTwo_start c rs w
  self_conj := givenJets_self_conj c rs w
  self_conj_flip k hk hn fixed :=
    let refl := (givenJets_reflection c rs w k hk).2 hn fixed
    ⟨refl.1.1,refl.2.1,refl.1.2,refl.2.2⟩

end
end AlpogeBuckmaster.Translation.ProfileField
