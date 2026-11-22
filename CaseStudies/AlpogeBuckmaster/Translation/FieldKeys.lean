import Auxiliary.MemberData
import Translation.JetSplineData
import Auxiliary.RadialTables

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode
open Breakdown.CertCell.GivenShape
noncomputable section

def Member.paperKey (r : Member) : FieldKey :=
  ⟨(r.label.1,r.label.2.1),r.label.2.2⟩

private def unusedJet : Breakdown.CertCell.GivenShape.JetSpline :=
  ⟨⟨[],0,0⟩,⟨[],0,0⟩,fun _ _ => 0⟩

private def jetAt (w : Tensor (Vec n)) (offset : ℕ) (t x : JetSpline.Axis) :=
  JetSpline.decode t x ((ShiftEnclosure.slice (.here : Slot [Vec n] _) offset).eval (.cons w .nil))

/-- Decode the two consecutive jet tables. On the axis they are the stream and swirl,
and the following pair of real entries gives the complex axis coefficient. -/
def Member.paperJets (c : Chart) (r : Member) (v : Tensor (r.localData c)) : JetKeyData :=
  match r with
  | .nonaxis g k .. =>
    let next := header c + (JetSpline.Data g.radialT g.radialX).shape.head!
    ⟨jetAt v (header c) g.radialT g.radialX,jetAt v next g.polarT g.polarX,
     unusedJet,unusedJet,0,k.extraLow+2,k.extraHigh+1⟩
  | .axis g high .. =>
    let next := header c + (JetSpline.Data g.radialT g.radialX).shape.head!
    let axis := next + (JetSpline.Data g.polarT g.polarX).shape.head!
    ⟨unusedJet,unusedJet,jetAt v (header c) g.radialT g.radialX,jetAt v next g.polarT g.polarX,
     ⟨ShiftEnclosure.packedEntry v axis 0,ShiftEnclosure.packedEntry v axis 1⟩,1,high+1⟩

private def fromOffset (c : Chart) (w : Tensor (Vec n)) (offset : Nat) : List Member → GivenJetData
  | [] => ⟨∅,fun _ => ⟨unusedJet,unusedJet,unusedJet,unusedJet,0,0,0⟩⟩
  | r::rs =>
    let tail := fromOffset c w (offset+r.width) rs
    let v := (gather c r offset (.here : Slot [Vec n] _)).eval (.cons w .nil)
    ⟨insert r.paperKey tail.keys,fun k => if k=r.paperKey then r.paperJets c v else tail.data k⟩

/-- The paper's representative data constructed entirely from the field vector. -/
def givenJets (c : Chart) (rs : List Member) (w : Tensor (Data c rs)) : GivenJetData :=
  fromOffset c w (common c) rs

private theorem keys_fromOffset (c : Chart) (w : Tensor (Vec n)) (offset : ℕ) (rs : List Member) :
    (fromOffset c w offset rs).keys = (rs.map Member.paperKey).toFinset := by
  induction rs generalizing offset with
  | nil => rfl
  | cons r rs ih => simp [fromOffset,ih]

theorem givenJets_keys (c : Chart) (rs : List Member) (w : Tensor (Data c rs)) :
    (givenJets c rs w).keys = (rs.map Member.paperKey).toFinset := keys_fromOffset _ _ _ _

private theorem orders (c : Chart) (w : Tensor (Vec n)) (offset : ℕ) (rs : List Member)
    (k : FieldKey) (hk : k ∈ (fromOffset c w offset rs).keys) :
    (k.label.1 ≠ 0 → 2 ≤ ((fromOffset c w offset rs).data k).lowOrder) ∧
    1 ≤ ((fromOffset c w offset rs).data k).highOrder := by
  induction rs generalizing offset with
  | nil => simp [fromOffset] at hk
  | cons r rs ih =>
    by_cases eq : k=r.paperKey
    · subst k
      simp only [fromOffset,ite_true]
      cases r <;> simp [Member.paperJets,Member.paperKey,Member.label]
    · simp only [fromOffset,Finset.mem_insert,eq,false_or] at hk
      simpa only [fromOffset,ite_eq_right eq] using ih _ hk

theorem givenJets_orders (c : Chart) (rs : List Member) (w : Tensor (Data c rs))
    (k : FieldKey) (hk : k ∈ (givenJets c rs w).keys) :
    (k.label.1 ≠ 0 → 2 ≤ ((givenJets c rs w).data k).lowOrder) ∧
    1 ≤ ((givenJets c rs w).data k).highOrder := orders _ _ _ _ k hk

attribute [local irreducible] Region.Mem in
theorem witness_disjoint (c : Chart) (rs : List Member) (w : (certificate c rs).witness) :
    rs.Pairwise (fun a b => a.label ∉ orbit b.label) := by
  let xs : Tuple Tensor [R0] := .cons (fun _ => 1) .nil
  have hp : (certificate c rs).premise.Mem w.val xs := by
    unfold Region.Mem; exact ⟨fun _ => zero_lt_one,trivial⟩
  have pass := w.property xs hp
  simp only [certificate,Region.inter_mem] at pass
  have hd := pass.1
  unfold Region.Mem at hd
  have h := hd.1 (fun i => Fin.elim0 i)
  by_contra bad
  let test : Step [Data c rs,R0] R0 := ∑ᵀ over [] =>
    if rs.Pairwise (fun a b => a.label ∉ orbit b.label) then 1 else 0
  change 0 < test.eval (.cons w.val xs) (fun i => Fin.elim0 i) at h
  simp only [test,ite_eq_right bad] at h
  exact (lt_irrefl (0 : ℝ)) h

private theorem orbit_symm (a b : ℤ × ℤ × ℤ) (h : a ∈ orbit b) : b ∈ orbit a := by
  obtain ⟨a,l,j⟩ := a
  obtain ⟨b,m,k⟩ := b
  simp [orbit] at h ⊢
  rcases h with e|e|e|e <;> obtain ⟨rfl,rfl,rfl⟩ := e <;> simp

private theorem unique_labels (rs : List Member) (h : rs.Pairwise (fun a b => a.label ∉ orbit b.label))
    (a b : Member) (ha : a ∈ rs) (hb : b ∈ rs) (same : a.label ∈ orbit b.label) :
    a=b := by
  induction rs with
  | nil => simp at ha
  | cons r rs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with e | haTail
    · subst a
      rcases List.mem_cons.mp hb with e | hbTail
      · exact e.symm
      · exact False.elim (first b hbTail same)
    · rcases List.mem_cons.mp hb with e | hbTail
      · subst b; exact False.elim (first a haTail (orbit_symm _ _ same))
      · exact ih rest haTail hbTail

private theorem fromOffset_at (c : Chart) (w : Tensor (Vec n)) (offset : ℕ)
    (pre : List Member) (r : Member) (post : List Member)
    (hd : (pre++r::post).Pairwise (fun a b => a.label ∉ orbit b.label)) :
    (fromOffset c w offset (pre++r::post)).data r.paperKey =
      r.paperJets c ((gather c r (offset+(pre.map Member.width).sum) (.here : Slot [Vec n] _)).eval
        (.cons w .nil)) := by
  induction pre generalizing offset with
  | nil => simp [fromOffset]
  | cons a pre ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp hd
    have ne : r.paperKey ≠ a.paperKey := by
      intro eq
      have tags := congrArg (fun k : FieldKey => (k.label.1,k.label.2,k.phaseIndex)) eq
      change r.label = a.label at tags
      apply first r (by simp)
      rw [tags]
      simp [orbit]
    simpa only [List.cons_append,fromOffset,ite_eq_right ne,List.map_cons,List.sum_cons,Nat.add_assoc]
      using ih (offset+a.width) rest

/-- Looking up any declared key in the paper object yields the jets of its certified
local tensor, even when the key occurs at the end of the packed vector. -/
theorem givenJets_at (c : Chart) (pre : List Member) (r : Member) (post : List Member)
    (w : (certificate c (pre++r::post)).witness) :
    (givenJets c (pre++r::post) w.val).data r.paperKey =
      r.paperJets c (memberWitness c pre r post w).val :=
  fromOffset_at c w.val (common c) pre r post (witness_disjoint c _ w)

/-- The static orbit check implies precisely the paper's one-per-orbit condition
on the decoded representative set. -/
theorem givenJets_one_per_orbit (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (k : FieldKey) (hk : k ∈ (givenJets c rs w.val).keys)
    (q : FieldKey) (hq : q ∈ (givenJets c rs w.val).keys)
    (h : q=k.negKey ∨ q=k.flipKey ∨ q=k.flipKey.negKey) : q=k := by
  simp only [givenJets_keys,List.mem_toFinset,List.mem_map] at hk hq
  obtain ⟨a,ha,rfl⟩ := hk
  obtain ⟨b,hb,rfl⟩ := hq
  apply congrArg Member.paperKey
  apply unique_labels rs (witness_disjoint c rs w) _ _ hb ha
  let tag (k : FieldKey) := (k.label.1,k.label.2,k.phaseIndex)
  rcases h with e|e|e <;> have eq := congrArg tag e <;>
    simp [tag,Member.paperKey,FieldKey.negKey,FieldKey.flipKey,Breakdown.CertCell.labelFlip] at eq <;>
    simp [orbit,eq]

end
end AlpogeBuckmaster.Translation.ProfileField
