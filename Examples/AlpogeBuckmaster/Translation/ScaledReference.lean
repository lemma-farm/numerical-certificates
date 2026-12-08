import Auxiliary.ScaledReferenceMember

namespace AlpogeBuckmaster.Translation.ScaledReference
open NumericalCertificates RealNode ProfileField Breakdown.CertCell.GivenShape
open private fromOffset unusedJet from Translation.FieldKeys
noncomputable section

def values (c : Chart) (rs : List Member) (s : Tensor (Data c rs)) : Tensor (ProfileField.Data c rs) :=
  sliceValues s 0

private def localValues (c : Chart) (r : Member) (w : Tensor (Vec m)) (offset : ℕ) :
    Tensor (r.localData c) :=
  (gather c r offset (.here : Slot [Vec m] _)).eval (.cons w .nil)

private def decodeFrom (c : Chart) (w : Tensor (Vec m)) (extra : Tensor (Vec n))
    (offset idx : ℕ) : List Member → ScaledJetData
  | [] => ⟨∅,fun _ => emptyKey⟩
  | r::rs =>
    let tail := decodeFrom c w extra (offset+r.width) (idx+extraWidth r) rs
    let head := decodeMember c r (localValues c r w offset) extra idx
    ⟨insert r.paperKey tail.keys,fun k => if k=r.paperKey then head else tail.data k⟩

/-- Recover the scaled representative jets and their conversion data
from the candidate's scaled suffix. -/
def decode (c : Chart) (rs : List Member) (s : Tensor (Data c rs)) : ScaledJetData :=
  decodeFrom c (values c rs s) s (common c) (ProfileField.Data c rs).shape.head! rs

private theorem decodeFrom_values (c : Chart) (w : Tensor (Vec m)) (e : Tensor (Vec n))
    (offset idx : ℕ) (rs : List Member) :
    (decodeFrom c w e offset idx rs).coefValueSets = fromOffset c w offset rs := by
  induction rs generalizing offset idx with
  | nil => rfl
  | cons r rs ih =>
    have tail := ih (offset+r.width) (idx+extraWidth r)
    have keys := congrArg GivenJetData.keys tail
    have table (k : FieldKey) := congrFun (congrArg GivenJetData.data tail) k
    simp only [ScaledJetData.coefValueSets] at keys table
    simp only [decodeFrom, fromOffset, ScaledJetData.coefValueSets, GivenJetData.mk.injEq]
    refine ⟨congrArg (insert r.paperKey) keys, ?_⟩
    funext k
    by_cases h : k = r.paperKey
    · simp [h, decodeMember_values, localValues]
    · simpa only [ite_eq_right h] using table k

theorem decode_values (c : Chart) (rs : List Member) (s : Tensor (Data c rs)) :
    (decode c rs s).coefValueSets = givenJets c rs (values c rs s) :=
  decodeFrom_values c (values c rs s) s _ _ rs

attribute [local irreducible] Region.Mem

private theorem checks_sound (c : Chart) (o s : Tensor (Vec m)) (e : Tensor (Vec n))
    (offset idx : ℕ) (rs : List Member)
    (pass : ∀ ε : ℝ, 0 < ε → (checksFrom c m n offset idx rs).Mem o
      (.cons s (.cons e (.cons (fun _ => ε) .nil)))) :
    let S := decodeFrom c s e offset idx rs
    (∀ k, ((fromOffset c o offset rs).data k).toAmp = (S.toJets.data k).toAmp) ∧
    (∀ k ∈ S.keys, ScaleRequirements k (S.data k)) := by
  induction rs generalizing offset idx with
  | nil =>
    constructor
    · intro k
      simp only [fromOffset, decodeFrom, ScaledJetData.toJets, ScaledKeyData.toJets, emptyKey, unused_toJet]
    · intro k hk
      simp [decodeFrom] at hk
  | cons r rs ih =>
    have head : MemberPass c r (localValues c r o offset) (localValues c r s offset) e idx := by
      intro ε he
      have h := pass ε he
      simp only [checksFrom, Region.inter_mem] at h
      have hd := h.1
      unfold Region.Mem at hd ⊢
      change allPositive _ ((TensorMap.pipeMaps _ _).eval _) at hd
      rw [TensorMap.pipeMaps_eval] at hd
      exact hd
    have tail := ih (offset+r.width) (idx+extraWidth r) (fun ε he => by
      have h := pass ε he
      simp only [checksFrom, Region.inter_mem] at h
      exact h.2)
    have fm := member_amp_eq c r _ _ e idx head
    have fs := member_scales c r _ _ e idx head
    constructor
    · intro k
      by_cases he : k = r.paperKey
      · simpa only [fromOffset, decodeFrom, ScaledJetData.toJets, ite_eq_left he, localValues] using fm
      · simpa only [fromOffset, decodeFrom, ScaledJetData.toJets, ite_eq_right he] using tail.1 k
    · intro k hk
      by_cases he : k = r.paperKey
      · subst k
        simpa only [decodeFrom, ite_true] using fs
      · simp only [decodeFrom, Finset.mem_insert, he, false_or] at hk
        simpa only [decodeFrom, ite_eq_right he] using tail.2 k hk

def Passes (c : Chart) (rs : List Member) (o : Tensor (ProfileField.Data c rs))
    (s : Tensor (Data c rs)) : Prop :=
  ∀ ε : ℝ, 0 < ε → (region c rs).Mem o (.cons s (.cons (fun _ => ε) .nil))

private def value_witness (c : Chart) (rs : List Member) (o : Tensor (ProfileField.Data c rs))
    (s : Tensor (Data c rs)) (pass : Passes c rs o s) : (ProfileField.certificate c rs).witness := by
  refine ⟨values c rs s, ?_⟩
  intro e he
  cases e with
  | cons ε rest =>
    cases rest
    let i : Coord [] := fun h => Fin.elim0 h
    let z := ε i
    have hz : 0 < z := by
      unfold Region.Mem at he
      exact he.1 i
    have eq : ε = fun _ => z := by
      funext k
      have same : k=i := by funext h; exact Fin.elim0 h
      exact congrArg ε same
    rw [eq]
    have h := pass z hz
    simp only [region, Region.inter_mem] at h
    have hv := h.1
    unfold Region.Mem at hv ⊢
    change allPositive _ ((TensorMap.pipeMaps _ _).eval _) at hv
    rw [TensorMap.pipeMaps_eval] at hv
    exact hv

private theorem reference_checks (c : Chart) (rs : List Member) (o : Tensor (ProfileField.Data c rs))
    (s : Tensor (Data c rs)) (pass : Passes c rs o s) (ε : ℝ) (he : 0 < ε) :
    (checksFrom c (ProfileField.Data c rs).shape.head! (Data c rs).shape.head!
      (common c) (ProfileField.Data c rs).shape.head! rs).Mem o
      (.cons (values c rs s) (.cons s (.cons (fun _ => ε) .nil))) := by
  have h := pass ε he
  simp only [region, Region.inter_mem] at h
  have hm := h.2
  unfold Region.Mem at hm ⊢
  let maps := checksFrom c (ProfileField.Data c rs).shape.head! (Data c rs).shape.head!
    (common c) (ProfileField.Data c rs).shape.head! rs
  let project : TensorMap [ProfileField.Data c rs,Data c rs,R0]
      [ProfileField.Data c rs,ProfileField.Data c rs,Data c rs,R0] :=
    tensorMap [o,s,ε] =>
      letTensor table : ProfileField.Data c rs := ShiftEnclosure.slice s 0;
      yieldTensors [o,table,s,ε]
  let env : Tuple Tensor [ProfileField.Data c rs,Data c rs,R0] :=
    .cons o (.cons s (.cons (fun _ => ε) .nil))
  change allPositive maps.shapes ((project.pipeMaps maps.residuals).eval env) at hm
  erw [TensorMap.pipeMaps_eval project maps.residuals env] at hm
  exact hm

/-- The scaled suffix certifies the paper's scaled coefficient-value data and
identifies the ordinary reference model with its exact forward conversion. -/
theorem sound (c : Chart) (rs : List Member) (ordinary : Tensor (ProfileField.Data c rs))
    (scaled : Tensor (Data c rs)) (pass : Passes c rs ordinary scaled) :
    IsScaledJetData (decode c rs scaled) ∧
    (givenJets c rs ordinary).model = (decode c rs scaled).toJets.model := by
  let S := decode c rs scaled
  have h := checks_sound c ordinary (values c rs scaled) scaled _ _ rs
    (reference_checks c rs ordinary scaled pass)
  have checks : (∀ k, ((givenJets c rs ordinary).data k).toAmp = (S.toJets.data k).toAmp) ∧
      (∀ k ∈ S.keys, ScaleRequirements k (S.data k)) := h
  have val := ProfileField.isGivenJetData_of_witness c rs (value_witness c rs ordinary scaled pass)
  have keys : (givenJets c rs ordinary).keys = S.keys := by
    have valKeys := congrArg GivenJetData.keys (decode_values c rs scaled)
    change S.keys = (givenJets c rs (values c rs scaled)).keys at valKeys
    rw [valKeys, givenJets_keys, givenJets_keys]
  constructor
  · refine ⟨?_, fun k hk => (checks.2 k hk).1, fun k hk => (checks.2 k hk).2⟩
    rw [decode_values]
    exact val
  · change closureData (givenJets c rs ordinary).keys (fun k => ((givenJets c rs ordinary).data k).toAmp) =
      closureData S.keys (fun k => (S.toJets.data k).toAmp)
    rw [keys, funext checks.1]

/-- At the same shape parameters both the velocity field and the knot-zero
Hessian are the ones obtained from the certified scaled reference. -/
theorem fields_eq (c : Chart) (rs : List Member) (ordinary : Tensor (ProfileField.Data c rs))
    (scaled : Tensor (Data c rs)) (pass : Passes c rs ordinary scaled) (P : ShapeParams) :
    shapeInfoField P (givenJets c rs ordinary).model =
      shapeInfoField P (decode c rs scaled).toJets.model ∧
    knotZeroHess P (givenJets c rs ordinary).model =
      knotZeroHess P (decode c rs scaled).toJets.model := by
  rw [(sound c rs ordinary scaled pass).2]
  exact ⟨rfl,rfl⟩

end
end AlpogeBuckmaster.Translation.ScaledReference
