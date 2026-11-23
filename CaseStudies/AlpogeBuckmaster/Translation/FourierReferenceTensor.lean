import Auxiliary.FourierReferenceTensor
import Auxiliary.ComplexCoordinates
import Translation.FourierReference
import Translation.OrbitEvaluationField

namespace AlpogeBuckmaster.Translation.FourierReference

open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CoerciveWeak ProfileField ComplexNode ComplexNode.CoordinateEvaluation
open private addVectors sumMaps conjugate flipOutput flipInput keyValue selectedKeys memberMode memberMaps
  from Auxiliary.FourierReferenceTensor
open private singleton_repr paperKeys_nodup from Translation.OrbitEvaluationTensor
open Classical
noncomputable section

private theorem sumMaps_eval (maps : List (TensorMap T [CVec p])) (x : Tuple Tensor T) (i : Fin p) :
    ((sumMaps maps).eval x).get .here (vecCoord i) =
      (maps.map (fun f => (f.eval x).get .here (vecCoord i))).sum := by
  induction maps with
  | nil => rfl
  | cons a rest ih =>
    rw [sumMaps, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, List.map_cons, List.sum_cons, ← ih]
    generalize a.eval x = u
    generalize (sumMaps rest).eval x = v
    rw [singleton_repr u, singleton_repr v]
    change (∑ j : Coord [p], ∑ k : Coord [p],
      (u.get .here j + v.get .here k) * ((gate i (axis j) : ℤ) : ℂ) * ((gate i (axis k) : ℤ) : ℂ)) = _
    simp only [sum_gate_vec]
    rfl

private theorem conj_eval (x : Tuple Tensor [CVec p]) (i : Fin p) :
    (conjugate.eval x).get .here (vecCoord i) = starRingEnd ℂ (x.get .here (vecCoord i)) := by
  rw [singleton_repr x]
  change (∑ j : Coord [p], starRingEnd ℂ (x.get .here j) * ((gate i (axis j) : ℤ) : ℂ)) = _
  rw [sum_gate_vec]
  rfl

private theorem cast_frameSign (i : Fin 3) : (2 * (gate i 0 : ℝ) - 1) = frameSign i := by
  by_cases h : i = 0 <;> norm_num [gate_cast, frameSign, h]

private theorem flipOutput_eval (x : Tuple Tensor [ProfileKey.C3]) (i : Fin 3) :
    (flipOutput.eval x).get .here (vecCoord i) = (frameSign i : ℂ) * x.get .here (vecCoord i) := by
  rw [singleton_repr x]
  change (∑ j : Coord [3], ((2 * (gate i 0 : ℝ) - 1 : ℝ) : ℂ) * x.get .here j *
    ((gate i (axis j) : ℤ) : ℂ)) = _
  rw [sum_gate_vec, cast_frameSign]
  rfl

private theorem flipInput_eval (c : Chart) (r : Member) (w : Tensor (r.localData c))
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) :
    (flipInput c r).eval (memberInputs c r w q σ y) = memberInputs c r w q σ (flipPoint y) := by
  have eq (u : Coord [3]) : (∑ j : Coord [3], (2 * (gate (axis u) 0 : ℝ) - 1) * y (axis j) *
      (gate (axis u) (axis j) : ℝ)) = flipPoint y (axis u) := by
    rw [sum_gate_vec, cast_frameSign, flipPoint_apply]
    rfl
  have point := funext eq
  let args (v : Tensor (Vec 3)) : Tuple Tensor [r.localData c, Vec c.parameters, R0, Vec 3] :=
    .cons w (.cons q (.cons (fun _ => σ) (.cons v .nil)))
  exact congrArg args point

def FlipKeys (P : ShapeParams) (D : TimeFieldData) : Prop :=
  ∀ k ∈ D.keys, ∀ σ y i, keyVector P k.flipKey (D.amp k.flipKey) σ y i =
    (frameSign i : ℂ) * keyVector P k (D.amp k) σ (flipPoint y) i

private theorem keyValue_eval (c : Chart) (raw : Representative c p) (reflect : TensorMap [CVec p] [CVec p])
    (r : Member) (w : Tensor (r.localData c)) (q : Tensor (Vec c.parameters))
    (D : TimeFieldData) (F : FieldKey → Space → ℂ) (σ : ℝ) (y : Space) (i : Fin p) (sign : ℂ)
    (reflect_eval : ∀ x, (reflect.eval x).get .here (vecCoord i) = sign * x.get .here (vecCoord i))
    (rep : ∀ x, x = y ∨ x = flipPoint y → ((raw r).eval (memberInputs c r w q σ x)).get .here (vecCoord i) = F r.paperKey x)
    (neg : ∀ k ∈ D.keys, ∀ x, F k.negKey x = starRingEnd ℂ (F k x))
    (flip : ∀ k ∈ D.keys, ∀ x, F k.flipKey x = sign * F k (flipPoint x))
    (sub : keyOrbit r.paperKey ⊆ D.keys) (k : FieldKey) (hk : k ∈ keyOrbit r.paperKey) :
    ((keyValue c raw reflect r k).eval (memberInputs c r w q σ y)).get .here (vecCoord i) = F k y := by
  have hr : r.paperKey ∈ D.keys := sub (by simp [keyOrbit])
  have hrf : r.paperKey.flipKey ∈ D.keys := sub (by simp [keyOrbit])
  have flipped := flip r.paperKey hr y
  have base := rep y (Or.inl rfl)
  have mirror := rep (flipPoint y) (Or.inr rfl)
  unfold keyValue
  split_ifs with h₁ h₂ h₃
  · exact h₁ ▸ base
  · subst k
    rw [TensorMap.pipeMaps_eval, conj_eval, base, neg r.paperKey hr y]
  · subst k
    rw [TensorMap.pipeMaps_eval, reflect_eval, TensorMap.pipeMaps_eval, flipInput_eval, mirror, flipped]
  · have h₄ : k = r.paperKey.flipKey.negKey := by simpa [keyOrbit, h₁, h₂, h₃] using hk
    subst k
    rw [TensorMap.pipeMaps_eval, conj_eval, TensorMap.pipeMaps_eval, reflect_eval,
      TensorMap.pipeMaps_eval, flipInput_eval, mirror, ← flipped, neg r.paperKey.flipKey hrf y]

private theorem sum_toFinset {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (ls : List α) (h : ls.Nodup) (F : α → β) : (ls.map F).sum = ∑ a ∈ ls.toFinset, F a := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    simp only [List.nodup_cons] at h
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using h.1), ih h.2]

private theorem selectedKeys_eq (r : Member) (select : FieldKey → Bool) :
    (selectedKeys r select).toFinset = (keyOrbit r.paperKey).filter (fun k => select k) := by
  ext k
  simp [selectedKeys, keyOrbit]

private theorem memberMode_eval (c : Chart) (raw : Representative c p) (reflect : TensorMap [CVec p] [CVec p])
    (r : Member) (offset : ℕ) (select : FieldKey → Bool) (w : Tensor (Vec n)) (q : Tensor (Vec c.parameters))
    (D : TimeFieldData) (F : FieldKey → Space → ℂ) (σ : ℝ) (y : Space) (i : Fin p) (sign : ℂ)
    (reflect_eval : ∀ x, (reflect.eval x).get .here (vecCoord i) = sign * x.get .here (vecCoord i))
    (rep : ∀ x, x = y ∨ x = flipPoint y → ((raw r).eval (memberInputs c r
      ((gather c r offset (.here : Slot [Vec n] _)).eval (.cons w .nil)) q σ x)).get .here (vecCoord i) = F r.paperKey x)
    (neg : ∀ k ∈ D.keys, ∀ x, F k.negKey x = starRingEnd ℂ (F k x))
    (flip : ∀ k ∈ D.keys, ∀ x, F k.flipKey x = sign * F k (flipPoint x))
    (sub : keyOrbit r.paperKey ⊆ D.keys) :
    ((memberMode c r offset select raw reflect).eval
      (.cons w (.cons q (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil))))).get .here
      (vecCoord i) = ∑ k ∈ (keyOrbit r.paperKey).filter (fun k => select k), F k y := by
  rw [memberMode, TensorMap.pipeMaps_eval, sumMaps_eval, List.map_map]
  have hd : (selectedKeys r select).Nodup := (List.nodup_dedup _).filter _
  rw [sum_toFinset _ hd, selectedKeys_eq]
  refine Finset.sum_congr rfl fun k hk => ?_
  exact keyValue_eval c raw reflect r _ q D F σ y i sign reflect_eval rep neg flip sub k (Finset.mem_filter.mp hk).1

private theorem memberMaps_eval (c : Chart) (rs : List Member) (offset : ℕ) (select : FieldKey → Bool)
    (raw : Representative c p) (reflect : TensorMap [CVec p] [CVec p])
    (w : Tensor (Vec n)) (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) (i : Fin p)
    (F : Member → ℂ)
    (value : ∀ (pre : List Member) (r : Member) (post : List Member), rs = pre ++ r :: post →
      ((memberMode c r (offset + (pre.map Member.width).sum) select raw reflect).eval
        (.cons w (.cons q (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil))))).get .here
        (vecCoord i) = F r) :
    ((memberMaps c n select raw reflect offset rs).map (fun f => (f.eval
      (.cons w (.cons q (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil))))).get .here
      (vecCoord i))).sum = (rs.map F).sum := by
  induction rs generalizing offset with
  | nil => rfl
  | cons r rs ih =>
    simp only [memberMaps, List.map_cons, List.sum_cons]
    congr 1
    · simpa only [List.map_nil, List.sum_nil, Nat.add_zero] using value [] r rs rfl
    · apply ih
      intro pre m post h
      simpa only [List.map_cons, List.sum_cons, Nat.add_assoc] using
        value (r :: pre) m post (congrArg (r :: ·) h)

set_option maxHeartbeats 800000 in
/-- A complex orbit map gives the sum of any coordinate with the supplied
conjugation and reflection laws. The representative values may be derivatives. -/
theorem orbitMap_eval (c : Chart) (rs : List Member) (w : (ProfileField.certificate c rs).witness)
    (raw : Representative c p) (reflect : TensorMap [CVec p] [CVec p])
    (q : Tensor (Vec c.parameters)) (select : FieldKey → Bool) (σ : ℝ) (y : Space) (i : Fin p) (sign : ℂ)
    (F : FieldKey → Space → ℂ)
    (reflect_eval : ∀ x, (reflect.eval x).get .here (vecCoord i) = sign * x.get .here (vecCoord i))
    (rep : ∀ (pre : List Member) (r : Member) (post : List Member), rs = pre ++ r :: post → ∀ x, x = y ∨ x = flipPoint y →
      ((raw r).eval (memberInputs c r
        ((gather c r (common c + (pre.map Member.width).sum) (.here : Slot [Data c rs] _)).eval
          (.cons w.val .nil)) q σ x)).get .here (vecCoord i) = F r.paperKey x)
    (neg : ∀ k ∈ (givenJets c rs w.val).model.keys, ∀ x, F k.negKey x = starRingEnd ℂ (F k x))
    (flip : ∀ k ∈ (givenJets c rs w.val).model.keys, ∀ x, F k.flipKey x = sign * F k (flipPoint x)) :
    ((orbitMap c rs select raw reflect).eval
      (.cons w.val (.cons q (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil))))).get .here
      (vecCoord i) = ∑ k ∈ ((givenJets c rs w.val).model.keys.filter fun k => select k), F k y := by
  let J := givenJets c rs w.val
  let filtered (k : FieldKey) := (keyOrbit k).filter (fun u => select u)
  let coefficient (k : FieldKey) := ∑ u ∈ filtered k, F u y
  have keys : J.keys = (rs.map Member.paperKey).toFinset := givenJets_keys c rs w.val
  have paper : ∑ k ∈ (J.model.keys.filter fun k => select k), F k y = ∑ k ∈ J.keys, coefficient k := by
    change ∑ k ∈ (orbitClosure J.keys).filter (fun u => select u), F k y = _
    rw [orbitClosure_biUnion, Finset.filter_biUnion]
    apply Finset.sum_biUnion
    intro k hk u hu distinct
    exact (keyOrbit_disjoint (givenJets_one_per_orbit c rs w) hk hu distinct).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [paper, keys, ← sum_toFinset _ (paperKeys_nodup c rs w), orbitMap, sumMaps_eval, List.map_map]
  apply memberMaps_eval c rs (common c) select raw reflect w.val q σ y i (fun r => coefficient r.paperKey)
  intro pre r post e
  have hr : r.paperKey ∈ J.keys := by simp [keys, e]
  have sub (k : FieldKey) (hk : k ∈ keyOrbit r.paperKey) : k ∈ J.model.keys := by
    change k ∈ orbitClosure J.keys
    exact orbitClosure_biUnion J.keys ▸ Finset.mem_biUnion.mpr ⟨r.paperKey, hr, hk⟩
  exact memberMode_eval c raw reflect r _ select w.val q J.model F σ y i sign reflect_eval
    (rep pre r post e) neg flip sub

theorem orbitModeMap_eval_at (c : Chart) (rs : List Member) (w : (ProfileField.certificate c rs).witness)
    (raw : Representative c p) (reflect : TensorMap [CVec p] [CVec p])
    (q : Tensor (Vec c.parameters)) (ξ : Harmonic) (σ : ℝ) (y : Space) (i : Fin p) (sign : ℂ)
    (F : FieldKey → Space → ℂ)
    (reflect_eval : ∀ x, (reflect.eval x).get .here (vecCoord i) = sign * x.get .here (vecCoord i))
    (rep : ∀ (pre : List Member) (r : Member) (post : List Member), rs = pre ++ r :: post → ∀ x, x = y ∨ x = flipPoint y →
      ((raw r).eval (memberInputs c r
        ((gather c r (common c + (pre.map Member.width).sum) (.here : Slot [Data c rs] _)).eval
          (.cons w.val .nil)) q σ x)).get .here (vecCoord i) = F r.paperKey x)
    (neg : ∀ k ∈ (givenJets c rs w.val).model.keys, ∀ x, F k.negKey x = starRingEnd ℂ (F k x))
    (flip : ∀ k ∈ (givenJets c rs w.val).model.keys, ∀ x, F k.flipKey x = sign * F k (flipPoint x)) :
    ((orbitModeMap c rs ξ raw reflect).eval
      (.cons w.val (.cons q (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil))))).get .here
      (vecCoord i) = ∑ k ∈ matchingKeys 19 (givenJets c rs w.val).model ξ, F k y := by
  simpa only [orbitModeMap, decide_eq_true_eq, matchingKeys, ProfileKey.azimuthOrder] using
    orbitMap_eval c rs w raw reflect q (fun k => decide (labelHarmonic 19 k.label = ξ))
      σ y i sign F reflect_eval rep neg flip

theorem orbitModeMap_eval (c : Chart) (rs : List Member) (w : (ProfileField.certificate c rs).witness)
    (raw : Representative c p) (reflect : TensorMap [CVec p] [CVec p])
    (q : Tensor (Vec c.parameters)) (ξ : Harmonic) (σ : ℝ) (y : Space) (i : Fin p) (sign : ℂ)
    (F : FieldKey → Space → ℂ)
    (reflect_eval : ∀ x, (reflect.eval x).get .here (vecCoord i) = sign * x.get .here (vecCoord i))
    (rep : ∀ (pre : List Member) (r : Member) (post : List Member), rs = pre ++ r :: post → ∀ x,
      ((raw r).eval (memberInputs c r
        ((gather c r (common c + (pre.map Member.width).sum) (.here : Slot [Data c rs] _)).eval
          (.cons w.val .nil)) q σ x)).get .here (vecCoord i) = F r.paperKey x)
    (neg : ∀ k ∈ (givenJets c rs w.val).model.keys, ∀ x, F k.negKey x = starRingEnd ℂ (F k x))
    (flip : ∀ k ∈ (givenJets c rs w.val).model.keys, ∀ x, F k.flipKey x = sign * F k (flipPoint x)) :
    ((orbitModeMap c rs ξ raw reflect).eval
      (.cons w.val (.cons q (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil))))).get .here
      (vecCoord i) = ∑ k ∈ matchingKeys 19 (givenJets c rs w.val).model ξ, F k y := by
  simpa only [orbitModeMap, decide_eq_true_eq, matchingKeys, ProfileKey.azimuthOrder] using
    orbitMap_eval c rs w raw reflect q (fun k => decide (labelHarmonic 19 k.label = ξ))
      σ y i sign F reflect_eval (fun pre r post e x _ => rep pre r post e x) neg flip

theorem orbitAllMap_eval_at (c : Chart) (rs : List Member) (w : (ProfileField.certificate c rs).witness)
    (raw : Representative c p) (reflect : TensorMap [CVec p] [CVec p])
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) (i : Fin p) (sign : ℂ)
    (F : FieldKey → Space → ℂ)
    (reflect_eval : ∀ x, (reflect.eval x).get .here (vecCoord i) = sign * x.get .here (vecCoord i))
    (rep : ∀ (pre : List Member) (r : Member) (post : List Member), rs = pre ++ r :: post → ∀ x, x = y ∨ x = flipPoint y →
      ((raw r).eval (memberInputs c r
        ((gather c r (common c + (pre.map Member.width).sum) (.here : Slot [Data c rs] _)).eval
          (.cons w.val .nil)) q σ x)).get .here (vecCoord i) = F r.paperKey x)
    (neg : ∀ k ∈ (givenJets c rs w.val).model.keys, ∀ x, F k.negKey x = starRingEnd ℂ (F k x))
    (flip : ∀ k ∈ (givenJets c rs w.val).model.keys, ∀ x, F k.flipKey x = sign * F k (flipPoint x)) :
    ((orbitAllMap c rs raw reflect).eval
      (.cons w.val (.cons q (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil))))).get .here
      (vecCoord i) = ∑ k ∈ (givenJets c rs w.val).model.keys, F k y := by
  simpa only [orbitAllMap, Finset.filter_true, Bool.true_eq] using
    orbitMap_eval c rs w raw reflect q (fun _ => true) σ y i sign F reflect_eval rep neg flip

/-- The complex map sums the selected paper keys from the same certified
representative table, so it computes the full coefficient before taking any norm. -/
theorem velocityMap_eval (c : Chart) (rs : List Member) (w : (ProfileField.certificate c rs).witness)
    (q : Tensor (Vec c.parameters)) (ξ : Harmonic) (σ : ℝ) (y : Space) (i : Fin 3) :
    let P := movedShapeParams c rs w.val q
    let D := (givenJets c rs w.val).model
    ConjugateKeys P D → FlipKeys P D →
    ((velocityMap c rs ξ).eval
      (.cons w.val (.cons q (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil))))).get .here
      (vecCoord i) = ∑ k ∈ matchingKeys 19 D ξ, keyVector P k (D.amp k) σ y i := by
  intro P D neg flip
  let J := givenJets c rs w.val
  let F (k : FieldKey) (x : Space) := keyVector P k (D.amp k) σ x i
  apply orbitModeMap_eval c rs w (representativeValue c) flipOutput q ξ σ y i (frameSign i) F
    (fun x => flipOutput_eval x i) ?_ (fun k hk x => congrFun (neg k hk σ x) i) (fun k hk x => flip k hk σ x i)
  intro pre r post e x
  have hr : r.paperKey ∈ J.keys := by
    rw [show J.keys = _ from givenJets_keys c rs w.val]
    simp [e]
  dsimp only [F]
  rw [show D.amp r.paperKey = (J.data r.paperKey).toAmp from model_amp_repr J r.paperKey hr]
  subst rs
  cases r with
  | nonaxis g k hm hrad hpol =>
    exact nonaxis_evaluate c pre post g k hm hrad hpol w q σ x i
  | axis g high l j ht hx =>
    exact congrArg (fun t : Tuple Tensor [ProfileKey.C3] => t.get .here (vecCoord i))
      (axisEvaluate_member c pre post g high l j ht hx w q σ x)

/-- The velocity coefficient map evaluates the paper's Fourier projection. -/
theorem velocityMap_modeVel (c : Chart) (rs : List Member) (w : (ProfileField.certificate c rs).witness)
    (q : Tensor (Vec c.parameters)) (ξ : Harmonic) (σ : ℝ) (y : Space) (i : Fin 3) :
    let P := movedShapeParams c rs w.val q
    let D := (givenJets c rs w.val).model
    VelocityFormula P D → ConjugateKeys P D → FlipKeys P D →
    ((velocityMap c rs ξ).eval
      (.cons w.val (.cons q (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil))))).get .here
      (vecCoord i) = modeVel ξ (shapeInfoField P D) σ y i := by
  intro P D modes neg flip
  rw [velocityMap_eval c rs w q ξ σ y i neg flip]
  have h := congrArg (fun f : Fin 3 → ℂ => f i) (modes ξ σ y)
  have order : P.azimuthOrder = 19 := rfl
  simpa only [order, Finset.sum_apply] using h.symm

end
end AlpogeBuckmaster.Translation.FourierReference
