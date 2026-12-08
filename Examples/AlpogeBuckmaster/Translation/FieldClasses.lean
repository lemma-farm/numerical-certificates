import Translation.FieldKeys
import Translation.JetMesh

namespace AlpogeBuckmaster.Translation.ProfileKey
open NumericalCertificates RealNode
noncomputable section

def block (w : Tensor (Vec m)) (offset n : ℕ) : Tensor (Vec n) :=
  (ShiftEnclosure.slice (.here : Slot [Vec m] _) offset).eval (.cons w .nil)

attribute [local irreducible] Region.Mem

theorem block_pass (c : Certificate (Vec n) [R0]) (offset : ℕ)
    (v : Tensor (Vec m)) (ε : Tensor R0)
    (h : (onBlock (width:=m) offset c).Mem v (.cons ε .nil)) :
    c.conclusion.Mem (block v offset n) (.cons ε .nil) := by
  unfold Region.Mem at h ⊢
  change allPositive c.conclusion.shapes ((TensorMap.pipeMaps _ c.conclusion.residuals).eval (.cons v (.cons ε .nil))) at h
  rw [TensorMap.pipeMaps_eval] at h
  exact h

private def meshWitnesses (s : Layout) (v : Tensor (Data s))
    (pass : ∀ ε : Tensor R0, (∀ i, 0 < ε i) → (coreCertificate s).conclusion.Mem v (.cons ε .nil)) :
    let a := JetSpline.mesh s.radialT s.radialX
    let b := JetSpline.mesh s.polarT s.polarX
    (a.witness × b.witness) := by
  have checks (ε : Tensor R0) (he : ∀ i, 0 < ε i) := pass ε he
  simp only [coreCertificate,Region.inter_mem] at checks
  constructor
  · refine ⟨block v (radial s) _,?_⟩
    intro xs
    cases xs with | cons ε xs =>
    cases xs
    intro h
    unfold Region.Mem at h
    exact block_pass _ _ _ _ (checks ε h.1).2.2.1
  · refine ⟨block v (polar s) _,?_⟩
    intro xs
    cases xs with | cons ε xs =>
    cases xs
    intro h
    unfold Region.Mem at h
    exact block_pass _ _ _ _ (checks ε h.1).2.2.2

private theorem nonaxisPass (s : Layout) (k : Key) (hm hr hp)
    (w : (nonaxisCertificate s k hm hr hp).witness)
    (ε : Tensor R0) (he : ∀ i, 0 < ε i) :
    (coreCertificate s).conclusion.Mem w.val (.cons ε .nil) := by
  obtain ⟨v,ok⟩ := w
  have pass := ok (.cons ε .nil)
  dsimp only [nonaxisCertificate] at pass
  by_cases fixed : 2*k.timeLabel=k.azimuth ∧ k.phaseIndex=0
  · rw [ite_eq_left fixed] at pass
    exact ((Region.inter_mem _ _ _ _).mp (pass (by unfold Region.Mem; exact ⟨he,trivial⟩))).1
  · rw [ite_eq_right fixed] at pass
    exact pass (by unfold Region.Mem; exact ⟨he,trivial⟩)

private theorem axisPass (s : Layout) (d : ℕ) (l j : ℤ) (whole : Bool) (ht hx)
    (w : (axisCertificate s d l j whole ht hx).witness)
    (ε : Tensor R0) (he : ∀ i, 0 < ε i) :
    (coreCertificate s).conclusion.Mem (block w.val 0 (Data s).shape.head!) (.cons ε .nil) := by
  have hp : (axisCertificate s d l j whole ht hx).premise.Mem w.val (.cons ε .nil) := by
    unfold Region.Mem; exact ⟨he,trivial⟩
  have h := w.property _ hp
  simp only [axisCertificate,Region.inter_mem] at h
  exact block_pass _ _ _ _ h.2.1

private theorem block_prefix (w : Tensor (Vec total)) (m offset n : ℕ)
    (hm : m ≤ total) (hn : offset+n ≤ m) :
    block (block w 0 m) offset n = block w offset n := by
  funext u
  let i : Fin n := u 0
  have hu : u = vecCoord i := by
    funext j
    obtain rfl : j = 0 := Fin.ext (by have h := j.isLt; change j.val < 1 at h; exact Nat.lt_one_iff.mp h)
    rfl
  rw [hu]
  have read {l : ℕ} (v : Tensor (Vec l)) (a b : ℕ) (h : a+b ≤ l) (j : Fin b) :
      block v a b (vecCoord j) = v (vecCoord ⟨a+j.val,by omega⟩) :=
    ShiftEnclosure.slice_eval (.here : Slot [Vec l] _) (.cons v .nil) a h j
  let j : Fin m := ⟨offset+i.val,by omega⟩
  refine (read (block w 0 m) offset n hn i).trans ?_
  refine Eq.trans ?_ (read w offset n (hn.trans hm) i).symm
  simpa only [Nat.zero_add] using read w 0 m (by omega) j


/-- The verified meshes use the exact two blocks that the key evaluator reads. -/
theorem nonaxis_mesh_blocks (s : Layout) (k : Key) (hm hr hp)
    (w : (nonaxisCertificate s k hm hr hp).witness) :
    ∃ a : (JetSpline.mesh s.radialT s.radialX).witness,
    ∃ b : (JetSpline.mesh s.polarT s.polarX).witness,
      a.val = block w.val (radial s) _ ∧ b.val = block w.val (polar s) _ := by
  let meshes := meshWitnesses s w.val (nonaxisPass s k hm hr hp w)
  exact ⟨meshes.1,meshes.2,rfl,rfl⟩

/-- The stream and swirl are checked on a common prefix of the axis data.
Slicing this prefix gives the same two jet tensors as slicing the full data. -/
theorem axis_mesh_blocks (s : Layout) (d : ℕ) (l j : ℤ) (whole : Bool) (ht hx)
    (w : (axisCertificate s d l j whole ht hx).witness) :
    ∃ a : (JetSpline.mesh s.radialT s.radialX).witness,
    ∃ b : (JetSpline.mesh s.polarT s.polarX).witness,
      a.val = block w.val (radial s) _ ∧ b.val = block w.val (polar s) _ := by
  let m := (Data s).shape.head!
  let v := block w.val 0 m
  let meshes := meshWitnesses s v (axisPass s d l j whole ht hx w)
  have size : m ≤ (AxisData s d).shape.head! := by change m ≤ m+3+(d+1); omega
  refine ⟨meshes.1,meshes.2,?_,?_⟩
  · exact (show meshes.1.val = block v (radial s) _ from rfl).trans
      (block_prefix w.val m (radial s) _ size (Nat.le_add_right _ _))
  · exact (show meshes.2.val = block v (polar s) _ from rfl).trans
      (block_prefix w.val m (polar s) _ size le_rfl)

end
end AlpogeBuckmaster.Translation.ProfileKey

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode Breakdown.CertCell.GivenShape ProfileKey
noncomputable section

/-- The paper's two nonaxis regularity classes for an actual key lookup in the
decoded field. The mesh witnesses use the same blocks as the two decoded jets. -/
theorem nonaxis_jet_classes (c : Chart) (pre post : List Member) (g : MeshLayout) (k : Key)
    (hm : k.azimuth ≠ 0) (hr : 2 ≤ g.radialT.order) (hp : 2 ≤ g.polarX.order)
    (w : (certificate c (pre++Member.nonaxis g k hm hr hp::post)).witness) :
    let r := Member.nonaxis g k hm hr hp
    let J := (givenJets c (pre++r::post) w.val).data r.paperKey
    IsJetClass 2 1 J.radial ∧ IsJetClass 1 2 J.polar := by
  intro r J
  dsimp only [J]
  rw [givenJets_at]
  let W := memberWitness c pre r post w
  let s := layout c g
  obtain ⟨a,b,ha,hb⟩ := nonaxis_mesh_blocks s k hm hr hp W
  have h := JetSpline.decoded_class _ _ a _ _ hr g.radialX_order
  have h' := JetSpline.decoded_class _ _ b _ _ g.polarT_order hp
  rw [ha] at h
  rw [hb] at h'
  exact ⟨h,h'⟩

/-- The stream and swirl use the same coefficients as the mesh tests on the
prefix of the axis data. The complex axis coefficient and origin follow that prefix. -/
theorem axis_jet_classes (c : Chart) (pre post : List Member) (g : MeshLayout)
    (high : ℕ) (l j : ℤ) (ht : 2 ≤ g.radialT.order) (hx : 2 ≤ g.radialX.order)
    (w : (certificate c (pre++Member.axis g high l j ht hx::post)).witness) :
    let r := Member.axis g high l j ht hx
    let J := (givenJets c (pre++r::post) w.val).data r.paperKey
    IsJetClass 2 2 J.stream ∧ IsJetClass 1 1 J.swirl := by
  intro r J
  dsimp only [J]
  rw [givenJets_at]
  let W := memberWitness c pre r post w
  let s := layout c g
  obtain ⟨a,b,ha,hb⟩ := axis_mesh_blocks s c.originDegree l j c.wholeOrigin ht hx W
  have h := JetSpline.decoded_class _ _ a _ _ ht hx
  have h' := JetSpline.decoded_class _ _ b _ _ g.polarT_order g.polarX_order
  rw [ha] at h
  rw [hb] at h'
  exact ⟨h,h'⟩

/-- All four class requirements of `IsGivenJetData` on the decoded finite key set. -/
theorem givenJets_classes (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (k : FieldKey) (hk : k ∈ (givenJets c rs w.val).keys) :
    let j := (givenJets c rs w.val).data k
    (k.label.1 ≠ 0 → IsJetClass 2 1 j.radial ∧ IsJetClass 1 2 j.polar) ∧
    (k.label.1 = 0 → IsJetClass 2 2 j.stream ∧ IsJetClass 1 1 j.swirl) := by
  simp only [givenJets_keys,List.mem_toFinset,List.mem_map] at hk
  obtain ⟨r,member,rfl⟩ := hk
  obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp member
  cases r with
  | nonaxis g k hm hr hp =>
    exact ⟨fun _ => nonaxis_jet_classes c pre post g k hm hr hp w,fun h => (hm h).elim⟩
  | axis g high l j ht hx =>
    exact ⟨fun h => (h rfl).elim,fun _ => axis_jet_classes c pre post g high l j ht hx w⟩

end
end AlpogeBuckmaster.Translation.ProfileField
