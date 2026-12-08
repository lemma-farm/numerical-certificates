import Auxiliary.ScaledReferenceJet
import Translation.FieldSymmetry

namespace AlpogeBuckmaster.Translation.ScaledReference
open NumericalCertificates RealNode ProfileField Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open private unusedJet jetAt from Translation.FieldKeys
noncomputable section

def unusedScaled : ScaledJetSpline :=
  ⟨⟨[],0,0,[],[]⟩,⟨[],0,0,[],[]⟩,fun _ _ => 0⟩

theorem unused_toJet : unusedScaled.toJet = unusedJet := by
  have empty : unusedScaled.tAxis.base.dofs = ∅ := by
    simp [unusedScaled, ScaledJetAxis.base, JetAxis.dofs, Breakdown.CellCert.GivenFields.cellCount]
  unfold ScaledJetSpline.toJet
  simp only [empty, Finset.sum_empty]
  rfl

def emptyKey : ScaledKeyData := ⟨unusedScaled,unusedScaled,unusedScaled,unusedScaled,0,0,0⟩

def secondJet (c : Chart) (r : Member) :=
  header c + (JetSpline.Data (grid r).radialT (grid r).radialX).shape.head!

def axisOffset (c : Chart) (r : Member) :=
  secondJet c r + (JetSpline.Data (grid r).polarT (grid r).polarX).shape.head!

def firstSpline (c : Chart) (r : Member) (v : Tensor (r.localData c)) (e : Tensor (Vec n)) (idx : ℕ) :=
  scaledSpline (grid r).radialT (grid r).radialX (sliceValues v (header c)) (sliceValues e idx)

def secondSpline (c : Chart) (r : Member) (v : Tensor (r.localData c)) (e : Tensor (Vec n)) (idx : ℕ) :=
  scaledSpline (grid r).polarT (grid r).polarX
    (sliceValues v (secondJet c r)) (sliceValues e (idx + (FirstExtras r).shape.head!))

def decodeMember (c : Chart) (r : Member) (v : Tensor (r.localData c))
    (e : Tensor (Vec n)) (idx : ℕ) : ScaledKeyData :=
  let first := firstSpline c r v e idx
  let second := secondSpline c r v e idx
  let j := r.paperJets c v
  if isAxis r then ⟨unusedScaled,unusedScaled,first,second,j.axisCoef,j.lowOrder,j.highOrder⟩
  else ⟨first,second,unusedScaled,unusedScaled,j.axisCoef,j.lowOrder,j.highOrder⟩

theorem decodeMember_values (c : Chart) (r : Member) (v : Tensor (r.localData c))
    (e : Tensor (Vec n)) (idx : ℕ) :
    (decodeMember c r v e idx).coefValueSets = r.paperJets c v := by
  cases r <;> rfl

def MemberPass (c : Chart) (r : Member) (o s : Tensor (r.localData c)) (e : Tensor (Vec n)) (idx : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → (memberRegion c r idx).Mem o (.cons s (.cons e (.cons (fun _ => ε) .nil)))

private theorem memberJetInputs_eval (c : Chart) (r : Member) (t x : JetSpline.Axis) (jo eo : ℕ)
    (o s : Tensor (r.localData c)) (e : Tensor (Vec n)) (ε : Tensor R0) :
    (memberJetInputs c r t x jo eo).eval (.cons o (.cons s (.cons e (.cons ε .nil)))) =
      .cons (sliceValues o jo) (.cons (sliceValues s jo) (.cons (sliceValues e eo) (.cons ε .nil))) := rfl

attribute [local irreducible] Region.Mem jetRegion memberJetInputs scaledSpline

set_option maxHeartbeats 600000 in
private theorem onMember (c : Chart) (r : Member) (t x : JetSpline.Axis) (jo eo : ℕ)
    (o s : Tensor (r.localData c)) (e : Tensor (Vec n))
    (pass : ∀ ε : ℝ, 0 < ε → (jetOnMember c r t x jo eo).Mem o (.cons s (.cons e (.cons (fun _ => ε) .nil)))) :
    JetPass t x (symmetric r) (sliceValues o jo) (sliceValues s jo) (sliceValues e eo) := by
  intro ε he
  have h := pass ε he
  unfold jetOnMember Region.Mem at h
  rw [TensorMap.pipeMaps_eval, memberJetInputs_eval c r t x jo eo o s e] at h
  unfold Region.Mem
  exact h

attribute [local irreducible] jetOnMember

set_option maxHeartbeats 600000 in
private theorem memberJets_pass (c : Chart) (r : Member) (o s : Tensor (r.localData c)) (e : Tensor (Vec n))
    (idx : ℕ) (pass : MemberPass c r o s e idx) :
    JetPass (grid r).radialT (grid r).radialX (symmetric r)
      (sliceValues o (header c)) (sliceValues s (header c)) (sliceValues e idx) ∧
    JetPass (grid r).polarT (grid r).polarX (symmetric r)
      (sliceValues o (secondJet c r)) (sliceValues s (secondJet c r))
      (sliceValues e (idx + (FirstExtras r).shape.head!)) := by
  have checks (ε : ℝ) (he : 0 < ε) :
      ((jetOnMember c r (grid r).radialT (grid r).radialX (header c) idx).inter
        (jetOnMember c r (grid r).polarT (grid r).polarX (secondJet c r) (idx+(FirstExtras r).shape.head!))).Mem
          o (.cons s (.cons e (.cons (fun _ => ε) .nil))) := by
    have h := pass ε he
    by_cases hr : isAxis r = true
    · simp only [memberRegion, hr, ite_true, Region.inter_mem] at h
      rw [Region.inter_mem]
      exact h.1
    · simpa only [memberRegion, ite_eq_right hr, secondJet] using h
  exact ⟨onMember c r (grid r).radialT (grid r).radialX (header c) idx o s e
      (fun ε he => ((Region.inter_mem _ _ _ _).mp (checks ε he)).1),
    onMember c r (grid r).polarT (grid r).polarX (secondJet c r) (idx+(FirstExtras r).shape.head!) o s e
      (fun ε he => ((Region.inter_mem _ _ _ _).mp (checks ε he)).2)⟩

private theorem slice_entry (w : Tensor (Vec m)) (off : ℕ) (i : Fin n) :
    sliceValues w off (vecCoord i) = ShiftEnclosure.packedEntry w off i := by
  change (∑ u : Coord [m], ((if ((u 0).val : ℤ) - ((off : ℤ)+(i.val : ℤ)) = 0 then 1 else 0 : ℤ) : ℝ) *
    w u) = _
  simpa only [Nat.cast_add, vectorEntry, ShiftEnclosure.packedEntry] using sum_delta_vector w (off+i.val)

set_option maxHeartbeats 800000 in
private theorem axis_margin_at (c : Chart) (r : Member) (o s : Tensor (r.localData c))
    (e : Tensor (Vec n)) (off : ℕ) (ε : ℝ) (i : Fin 2)
    (h : (axisCoefMargin c r off).Mem o (.cons s (.cons e (.cons (fun _ => ε) .nil)))) :
    0 < (vectorMargin (.here : Slot [Vec 2,Vec 2,R0] _) (.next .here) (.next (.next .here))).eval
        (.cons (sliceValues o off) (.cons (sliceValues s off) (.cons (fun _ => ε) .nil))) (vecCoord i) := by
  let residual := (vectorMargin (.here : Slot [Vec 2,Vec 2,R0] _) (.next .here) (.next (.next .here))).eval
    (.cons (sliceValues o off) (.cons (sliceValues s off) (.cons (fun _ => ε) .nil)))
  unfold Region.Mem at h
  have eval_eq : (axisCoefMargin c r off).residuals.eval
      (.cons o (.cons s (.cons e (.cons (fun _ => ε) .nil)))) = .cons residual .nil := rfl
  rw [eval_eq] at h
  exact h.1 (vecCoord i)

private theorem axisCoef_of_entries (c : Chart) (r : Member) (o s : Tensor (r.localData c))
    (entry : ∀ i : Fin 2, ShiftEnclosure.packedEntry o (axisOffset c r) i =
      ShiftEnclosure.packedEntry s (axisOffset c r) i) :
    (r.paperJets c o).axisCoef = (r.paperJets c s).axisCoef := by
  cases r with
  | nonaxis => rfl
  | axis => exact Complex.ext (entry 0) (entry 1)

set_option maxHeartbeats 600000 in
private theorem memberAxisCoef_eq (c : Chart) (r : Member) (o s : Tensor (r.localData c))
    (e : Tensor (Vec n)) (idx : ℕ) (pass : MemberPass c r o s e idx) (ha : isAxis r = true) :
    (r.paperJets c o).axisCoef = (r.paperJets c s).axisCoef := by
  let off := axisOffset c r
  have entries : sliceValues (n:=2) o off = sliceValues (n:=2) s off := by
    refine vector_agrees (sliceValues o off) (sliceValues s off) ?_
    intro ε he i
    have h := pass ε he
    simp only [memberRegion, ha, ite_true, Region.inter_mem] at h
    exact axis_margin_at c r o s e off ε i h.2
  apply axisCoef_of_entries c r o s
  intro i
  change ShiftEnclosure.packedEntry o off i = ShiftEnclosure.packedEntry s off i
  exact (slice_entry o off i).symm.trans
    ((congrFun entries (vecCoord i)).trans (slice_entry s off i))

set_option maxHeartbeats 600000 in
theorem member_amp_eq (c : Chart) (r : Member) (o s : Tensor (r.localData c))
    (e : Tensor (Vec n)) (idx : ℕ) (pass : MemberPass c r o s e idx) :
    (r.paperJets c o).toAmp = (decodeMember c r s e idx).toJets.toAmp := by
  obtain ⟨p₁,p₂⟩ := memberJets_pass c r o s e idx pass
  have first := jet_spline_eq (grid r).radialT (grid r).radialX (symmetric r)
    (sliceValues o (header c)) (sliceValues s (header c)) (sliceValues e idx) p₁
  have second := jet_spline_eq (grid r).polarT (grid r).polarX (symmetric r)
    (sliceValues o (secondJet c r)) (sliceValues s (secondJet c r))
    (sliceValues e (idx+(FirstExtras r).shape.head!)) p₂
  cases r with
  | nonaxis g k hm hr hp =>
    simp only [Member.paperJets, decodeMember, isAxis, Bool.false_eq_true, ite_false,
      ScaledKeyData.toJets, JetKeyData.toAmp, unused_toJet, KeyAmp.mk.injEq, and_true,
      firstSpline, secondSpline, secondJet, jetAt, sliceValues] at first second ⊢
    exact ⟨first,second⟩
  | axis g h l k ht hx =>
    have axis := memberAxisCoef_eq c (.axis g h l k ht hx) o s e idx pass rfl
    simp only [Member.paperJets, decodeMember, isAxis, ite_true,
      ScaledKeyData.toJets, JetKeyData.toAmp, unused_toJet, KeyAmp.mk.injEq, true_and, and_true,
      firstSpline, secondSpline, secondJet, jetAt, sliceValues] at first second axis ⊢
    exact ⟨first,second,axis⟩

def ScaleRequirements (k : FieldKey) (s : ScaledKeyData) : Prop :=
  (k.label.1 = 0 → HasSymmetricScale s.stream.xAxis ∧ HasSymmetricScale s.swirl.xAxis) ∧
  (k.label.1 ≠ 0 → k.flipKey.negKey = k →
    HasSymmetricScale s.radial.xAxis ∧ HasSymmetricScale s.polar.xAxis)

set_option maxHeartbeats 600000 in
theorem member_scales (c : Chart) (r : Member) (o s : Tensor (r.localData c))
    (e : Tensor (Vec n)) (idx : ℕ) (pass : MemberPass c r o s e idx) :
    ScaleRequirements r.paperKey (decodeMember c r s e idx) := by
  have both (h : symmetric r = true) :
      HasSymmetricScale (firstSpline c r s e idx).xAxis ∧ HasSymmetricScale (secondSpline c r s e idx).xAxis := by
    obtain ⟨x,y⟩ := memberJets_pass c r o s e idx pass
    rw [h] at x y
    exact ⟨jet_scale_symmetry (grid r).radialT (grid r).radialX (sliceValues o (header c))
      (sliceValues s (header c)) (sliceValues e idx) x,
      jet_scale_symmetry (grid r).polarT (grid r).polarX (sliceValues o (secondJet c r))
        (sliceValues s (secondJet c r)) (sliceValues e (idx+(FirstExtras r).shape.head!)) y⟩
  cases r with
  | axis g h l k ht hx =>
    exact ⟨fun _ => both rfl, fun hn => (hn rfl).elim⟩
  | nonaxis g k hm hr hp =>
    refine ⟨fun h => (hm h).elim, fun _ fixed => both ?_⟩
    have time := congrArg (fun q : FieldKey => q.label.2) fixed
    have phase := congrArg FieldKey.phaseIndex fixed
    change -(k.timeLabel-k.azimuth)=k.timeLabel at time
    change -k.phaseIndex=k.phaseIndex at phase
    change decide (2*k.timeLabel=k.azimuth ∧ k.phaseIndex=0) = true
    exact decide_eq_true (by omega)

end
end AlpogeBuckmaster.Translation.ScaledReference
