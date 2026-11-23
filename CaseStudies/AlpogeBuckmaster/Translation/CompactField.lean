import Certificate.CompactField
import Translation.CompactRegion
import Translation.CompactOrbit
import Translation.FieldSymmetry

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode ProfileKey Breakdown.CertCell.GivenShape
noncomputable section

private abbrev gathered (c : Chart) (r : Member) (w : Tensor (Vec m)) (start : ℕ) :=
  (gather c r start (.here : Slot [Vec m] _)).eval (.cons w .nil)

private theorem entry_fin (w : Tensor (Vec n)) (i : Fin n) :
    vectorEntry w i.val = w (vecCoord i) := dite_eq_left i.isLt

private theorem payload_read (c : Chart) (r : Member) (w : Tensor (Vec m)) (start i : ℕ)
    (fits : start+r.width ≤ m) (inside : i < r.width) :
    vectorEntry (gathered c r w start) (header c+i) = vectorEntry w (start+i) := by
  have bound : header c+i < r.localSize c := by rw [localSize_eq]; omega
  let a : Fin (r.localSize c) := ⟨header c+i,bound⟩
  let b : Fin m := ⟨start+i,by omega⟩
  have src : sourceIndex c r start a.val = b.val := by
    change sourceIndex c r start (header c+i) = start+i
    simp [sourceIndex,show ¬ header c+i < header c by omega,show header c+i < header c+r.width by omega]
  exact (entry_fin _ a).trans ((gather_entry c r start (.here : Slot [Vec m] _) (.cons w .nil) a b src).trans
    (entry_fin w b).symm)

private theorem payload_block (c : Chart) (r : Member) (w : Tensor (Vec m)) (start offset n : ℕ)
    (fits : start+r.width ≤ m) (inner : offset+n ≤ r.width) :
    block (gathered c r w start) (header c+offset) n = block w (start+offset) n := by
  funext u
  let i : Fin n := u 0
  have eta : vecCoord i = u := by funext a; exact Fin.cases rfl (fun j => Fin.elim0 j) a
  rw [← eta]
  have localBound : header c+offset+n ≤ r.localSize c := by rw [localSize_eq]; omega
  have outerBound : start+offset+n ≤ m := by omega
  have atEntry {k : ℕ} (v : Tensor (Vec k)) (base : ℕ) (bound : base+n ≤ k) :
      block v base n (vecCoord i) = vectorEntry v (base+i.val) :=
    ShiftEnclosure.slice_packedEntry (.here : Slot [Vec k] _) (.cons v .nil) base bound i
  rw [atEntry _ _ localBound,atEntry _ _ outerBound,Nat.add_assoc,Nat.add_assoc]
  exact payload_read c r w start (offset+i.val) fits (by have := i.isLt; omega)

private theorem active_support (c : Chart) (r : Member) (v : Tensor (r.localData c)) (e : ℝ)
    (first : SplineSupport e (JetSpline.decode r.meshLayout.radialT r.meshLayout.radialX
      (block v (header c) _)).toSpline)
    (second : SplineSupport e (JetSpline.decode r.meshLayout.polarT r.meshLayout.polarX
      (block v (header c+(JetSpline.Data r.meshLayout.radialT r.meshLayout.radialX).shape.head!) _)).toSpline)
    (axis : ∀ i : Fin r.axisWidth, vectorEntry v (header c+
      (JetSpline.Data r.meshLayout.radialT r.meshLayout.radialX).shape.head!+
      (JetSpline.Data r.meshLayout.polarT r.meshLayout.polarX).shape.head!+i.val) = 0) :
    KeySupport e r.paperKey.label.1 (r.paperJets c v).toAmp := by
  cases r with
  | nonaxis g k hm hr hp =>
    change KeySupport e k.azimuth _
    simp only [KeySupport,ite_eq_right hm]
    exact ⟨first,second⟩
  | axis g d l j ht hx =>
    refine ⟨first,second,?_⟩
    apply Complex.ext
    · exact axis (0 : Fin 2)
    · exact axis (1 : Fin 2)

attribute [local irreducible] Region.Mem

private theorem check_support (c : Chart) (r : CompactMember) (w : Tensor (Vec m)) (start : ℕ)
    (edge : Fin m) (fits : start+r.rep.width ≤ m)
    (checks : ∀ ε : Tensor R0, (∀ o, 0 < ε o) → (r.check start edge fits).Mem w (.cons ε .nil)) :
    KeySupport (w (vecCoord edge)) r.rep.paperKey.label.1 (r.rep.paperJets c (gathered c r.rep w start)).toAmp := by
  let g := r.rep.meshLayout
  let a := (JetSpline.Data g.radialT g.radialX).shape.head!
  let b := (JetSpline.Data g.polarT g.polarX).shape.head!
  have size : r.rep.width = a+b+r.rep.axisWidth := by obtain ⟨rep,x,y⟩ := r; cases rep <;> rfl
  have left : start+a ≤ m := by omega
  have right : start+a+b ≤ m := by omega
  have parts (ε : Tensor R0) (he : ∀ o, 0 < ε o) := checks ε he
  simp only [CompactMember.check,Region.inter_mem] at parts
  let first : (JetSpline.compactAt g.radialT g.radialX r.firstCut start edge left).witness := ⟨w,by
    intro xs h
    cases xs with | cons ε xs =>
    cases xs
    unfold Region.Mem at h
    exact (parts ε h.1).1⟩
  let second : (JetSpline.compactAt g.polarT g.polarX r.secondCut (start+a) edge right).witness := ⟨w,by
    intro xs h
    cases xs with | cons ε xs =>
    cases xs
    unfold Region.Mem at h
    exact (parts ε h.1).2.1⟩
  obtain ⟨ka,_,va⟩ := JetSpline.compactAt_support _ _ _ _ _ left first
  obtain ⟨kb,_,vb⟩ := JetSpline.compactAt_support _ _ _ _ _ right second
  apply active_support c r.rep (gathered c r.rep w start)
  · have eq : block (gathered c r.rep w start) (header c) a = block w start a := by
      simpa only [Nat.add_zero] using payload_block c r.rep w start 0 a fits (by omega)
    let pred (v : Tensor (Vec a)) := SplineSupport (w (vecCoord edge)) (JetSpline.decode g.radialT g.radialX v).toSpline
    exact (congrArg pred eq).mpr ⟨ka,va⟩
  · let pred (v : Tensor (Vec b)) := SplineSupport (w (vecCoord edge)) (JetSpline.decode g.polarT g.polarX v).toSpline
    exact (congrArg pred (payload_block c r.rep w start a b fits (by omega))).mpr ⟨kb,vb⟩
  · intro i
    have z : vectorEntry w (start+a+b+i.val) = 0 := by
      apply JetSpline.zeroBlock_zero w (start+a+b) i
      intro ε he
      have h := (parts (fun _ => ε) (fun _ => he)).2.2
      unfold Region.Mem at h
      exact h.1 (vecCoord i)
    have bound : a+b+i.val < r.rep.width := by have := i.isLt; omega
    change vectorEntry (gathered c r.rep w start) (header c+a+b+i.val) = 0
    have eq := payload_read c r.rep w start (a+b+i.val) fits bound
    simpa only [Nat.add_assoc] using eq.trans (by simpa only [Nat.add_assoc] using z)

private theorem selected_support (c : Chart) (w : Tensor (Vec m)) (edge : Fin m)
    (pre : List CompactMember) (r : CompactMember) (post : List CompactMember) (start : ℕ)
    (fits : start+(((pre++r::post).map CompactMember.rep).map Member.width).sum ≤ m)
    (ok : ∀ ε : Tensor R0, (∀ o, 0 < ε o) → (compactChecks edge start (pre++r::post) fits).Mem w (.cons ε .nil)) :
    KeySupport (w (vecCoord edge)) r.rep.paperKey.label.1 (r.rep.paperJets c
      (gathered c r.rep w (start+((pre.map CompactMember.rep).map Member.width).sum))).toAmp := by
  induction pre generalizing start with
  | nil =>
    simp only [List.map_nil,List.sum_nil,Nat.add_zero]
    have space : start+(r.rep.width+((post.map CompactMember.rep).map Member.width).sum) ≤ m := fits
    apply check_support c r w start edge (by omega)
    intro ε he
    exact ((Region.inter_mem _ _ _ _).mp (ok ε he)).1
  | cons s pre ih =>
    have space : start+(s.rep.width+(((pre++r::post).map CompactMember.rep).map Member.width).sum) ≤ m := fits
    have tail := ih (start+s.rep.width) (by omega) (fun ε he => ((Region.inter_mem _ _ _ _).mp (ok ε he)).2)
    simpa only [List.map_cons,List.sum_cons,Nat.add_assoc] using tail

/-- Project the ordinary finite field from the same packed compact field witness. -/
def compactField_base (c : Chart) (rs : List CompactMember) (edge)
    (w : (compactField c rs edge).witness) : (certificate c (rs.map CompactMember.rep)).witness :=
  ⟨w.val,fun xs h => ((Region.inter_mem _ _ _ _).mp (w.property xs h)).1⟩

private theorem lookup_at (c : Chart) (members pre : List Member) (r : Member) (post : List Member)
    (split : members = pre++r::post) (w : (certificate c members).witness) :
    (givenJets c members w.val).data r.paperKey =
      r.paperJets c (gathered c r w.val (common c+(pre.map Member.width).sum)) := by
  subst members
  exact givenJets_at c pre r post w

/-- Every representative uses the exact coefficient blocks tested for the
common physical break. Both real entries of an axis coefficient are checked. -/
theorem compactField_reps (c : Chart) (rs : List CompactMember) (edge) (w : (compactField c rs edge).witness) :
    let J := givenJets c (rs.map CompactMember.rep) w.val
    ∀ k ∈ J.keys, KeySupport (w.val (vecCoord edge)) k.label.1 (J.data k).toAmp := by
  intro J k hk
  simp only [J,givenJets_keys,List.mem_toFinset,List.mem_map] at hk
  obtain ⟨_,⟨r,hr,rfl⟩,rfl⟩ := hk
  obtain ⟨pre,post,split⟩ := List.append_of_mem hr
  have members : rs.map CompactMember.rep = pre.map CompactMember.rep ++ r.rep :: post.map CompactMember.rep := by
    simp [split]
  dsimp only [J]
  have atKey : (givenJets c (rs.map CompactMember.rep) w.val).data r.rep.paperKey =
      r.rep.paperJets c (gathered c r.rep w.val (common c+((pre.map CompactMember.rep).map Member.width).sum)) :=
    lookup_at c _ _ _ _ members (compactField_base c rs edge w)
  rw [atKey]
  have checks (ε : Tensor R0) (he : ∀ o, 0 < ε o) := w.property (.cons ε .nil)
    (by unfold Region.Mem; exact ⟨he,trivial⟩)
  have atList (all : List CompactMember) (eq : rs = all)
      (fits : common c+((all.map CompactMember.rep).map Member.width).sum ≤ (Data c (rs.map CompactMember.rep)).shape.head!) :
      ∀ ε : Tensor R0, (∀ o, 0 < ε o) → (compactChecks edge (common c) all fits).Mem w.val (.cons ε .nil) := by
    subst all
    intro ε he
    exact ((Region.inter_mem _ _ _ _).mp ((Region.inter_mem _ _ _ _).mp (checks ε he)).2).2
  have fits : common c+(((pre++r::post).map CompactMember.rep).map Member.width).sum ≤
      (Data c (rs.map CompactMember.rep)).shape.head! := by subst rs; exact le_rfl
  exact selected_support c w.val edge pre r post (common c) fits (atList _ split fits)

/-- A compact field witness gives the exact edge and support for every key in
the paper's orbit-closed model, including the case of no representatives. -/
theorem compactField_support (c : Chart) (rs : List CompactMember) (edge) (w : (compactField c rs edge).witness) :
    let J := givenJets c (rs.map CompactMember.rep) w.val
    let e := w.val (vecCoord edge)
    IsGivenJetData J ∧ e < 1 ∧ HasEdgeBreak e J.model ∧
      ∀ k ∈ J.model.keys, KeySupport e k.label.1 (J.model.amp k) := by
  intro J e
  have all := model_keySupport J e (compactField_reps c rs edge w)
  have check := w.property (.cons (fun _ => 1) .nil) (by unfold Region.Mem; exact ⟨fun _ => zero_lt_one,trivial⟩)
  have cap := ((Region.inter_mem _ _ _ _).mp ((Region.inter_mem _ _ _ _).mp check).2).1
  unfold Region.Mem at cap
  have pos := cap.1 (fun j => Fin.elim0 j)
  let read := ∑ a : Coord [(Data c (rs.map CompactMember.rep)).shape.head!], ((if ((a 0).val : ℤ)-edge.val=0 then 1 else 0 : ℤ) : ℝ)*w.val a
  change 0 < ∑ _ : Coord [], (1-read) at pos
  have same : read=e := sum_delta_vector_fin w.val edge
  have lt : e < 1 := by simpa [Coord,same] using pos
  refine ⟨isGivenJetData_of_witness c (rs.map CompactMember.rep) (compactField_base c rs edge w),lt,?_,all⟩
  intro k mem
  constructor
  · intro ax
    have parts := all k mem
    simp only [KeySupport,ite_eq_right ax] at parts
    exact ⟨parts.1.1,parts.2.1⟩
  · intro ax
    have parts := all k mem
    simp only [KeySupport,ite_eq_left ax] at parts
    exact ⟨parts.1.1,parts.2.1.1⟩

/-- The standalone package proves the finite input required by the upstream
regularity lemmas. In the authors' development, `regularity` is the composition
of `givenJetDataValid` with `closureDataValid` for any jet data. -/
theorem compactField_of_jet_regularity
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (c : Chart) (rs : List CompactMember) (edge) (w : (compactField c rs edge).witness) :
    IsCompactTimeFieldData (w.val (vecCoord edge)) (givenJets c (rs.map CompactMember.rep) w.val).model := by
  have facts := compactField_support c rs edge w
  exact (model_compact _ _ facts.2.1 (regularity _ facts.1) (compactField_reps c rs edge w)).1

end
end AlpogeBuckmaster.Translation.ProfileField
