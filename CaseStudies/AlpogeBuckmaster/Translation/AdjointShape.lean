import Certificate.AdjointShape
import Translation.CompactOrbit
import Translation.FieldSymmetry
import Translation.OriginShape

/-! The adjoint shape layout has its own witness. It installs the adjoint set
and the shape fields in ambient cell data, with the same azimuthal order. -/

namespace AlpogeBuckmaster.Translation.AdjointShape
open NumericalCertificates RealNode ProfileField
open Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open private in_representatives from Translation.CompactOrbit
noncomputable section

private def readField (c : Chart) (rs : List Member) (offset : ℕ) (w : Tensor (Vec n)) :
    Tensor (ProfileField.Data c rs) :=
  (fieldView c rs offset (.here : Slot [Vec n] _)).eval (.cons w .nil)

/-- The shared prefix is preserved and the rest of the output reads consecutive
coordinates of the selected jet payload. -/
theorem fieldView_entry (c : Chart) (rs : List Member) (off : ℕ) (w : Tensor (Vec n))
    (i : Fin (ProfileField.Data c rs).shape.head!) :
    (fieldView c rs off (.here : Slot [Vec n] _)).eval (.cons w .nil) (vecCoord i) =
      vectorEntry w (if i.val < common c then i.val else off + (i.val-common c)) := by
  let m := (ProfileField.Data c rs).shape.head!
  let cut := common c
  let src := if i.val < cut then i.val else off + (i.val-cut)
  have hcut : cut ≤ m := Nat.le_add_right _ _
  have hi : i.val < m := i.isLt
  have flag := before_eval (V := fun _ => Empty) (fun {_} x => x.elim)
    (.integer i.val) hcut (by simp [Expr.eval]) (by
      change (i.val : ℤ) < (m : ℤ)
      exact_mod_cast hi)
  change (if ((i.val : ℤ)+m-cut)/m=0 then (1 : ℤ) else 0) =
    (if (i.val : ℤ) < cut then 1 else 0) at flag
  have index : (i.val : ℤ) + (1 - (if ((i.val : ℤ)+m-cut)/m=0 then 1 else 0))*((off : ℤ)-cut) =
      (src : ℤ) := by
    rw [flag]
    by_cases h : i.val < cut
    · simp [h, src, (show (i.val : ℤ) < cut by exact_mod_cast h)]
    · have hc : cut ≤ i.val := Nat.le_of_not_gt h
      have hc' : ¬(i.val : ℤ) < cut := by exact_mod_cast h
      simp [src,h,hc',Nat.cast_sub hc]
      ring
  change (∑ u : Coord [n],
    ((if (↑(u 0).val : ℤ) - ((i.val : ℤ) + (1 - (if ((i.val : ℤ)+m-cut)/m=0 then 1 else 0)) *
      ((off : ℤ)-cut)) = 0 then 1 else 0 : ℤ) : ℝ) * w u) = vectorEntry w src
  rw [index]
  exact sum_delta_vector w src

def chartData (s : Layout k) (w : Tensor (Data s)) : Tensor (ProfileField.Data s.chart []) :=
  readField s.chart [] (common s.chart) w

def fieldData (s : Layout k) (w : Tensor (Data s)) (i : Fin k) :
    Tensor (ProfileField.Data s.chart (s.members i)) :=
  readField s.chart (s.members i) (s.offset i) w

private theorem offset_fits (s : Layout k) (i : Fin k) :
    s.offset i + s.width i ≤ (Data s).shape.head! := by
  let sizes := List.ofFn s.width
  have h : i.val < sizes.length := by simp [sizes]
  have split := congrArg List.sum (List.take_append_drop i.val sizes)
  rw [List.sum_append, List.drop_eq_getElem_cons h, List.sum_cons] at split
  have width : sizes[i.val] = s.width i := List.getElem_ofFn h
  rw [width] at split
  change common s.chart + (sizes.take i.val).sum + s.width i ≤ common s.chart + sizes.sum
  omega

private theorem source_lt (s : Layout k) (i : Fin k)
    (j : Fin (ProfileField.Data s.chart (s.members i)).shape.head!) :
    (if j.val < common s.chart then j.val else s.offset i + (j.val-common s.chart)) <
      (Data s).shape.head! := by
  have size : j.val < common s.chart + s.width i := j.isLt
  have total := offset_fits s i
  have hprefix : common s.chart ≤ s.offset i := Nat.le_add_right _ _
  split <;> omega

/-- Every field coordinate reads an in-bounds entry from either the common
prefix or that field's own payload. -/
theorem fieldData_entry (s : Layout k) (w : Tensor (Data s)) (i : Fin k)
    (j : Fin (ProfileField.Data s.chart (s.members i)).shape.head!) :
    fieldData s w i (vecCoord j) = w (vecCoord ⟨_, source_lt s i j⟩) :=
  (fieldView_entry s.chart (s.members i) (s.offset i) w j).trans
    (dite_eq_left (source_lt s i j))

/-- The shape header and the field coefficients are projections of the same
packed tensor used in the adjoint certificate. -/
def decode (s : Layout k) (w : Tensor (Data s)) : AdjointShapeEntry k where
  params := shapeParams s.chart [] (chartData s w)
  field i := (givenJets s.chart (s.members i) (fieldData s w i)).model

def activeSet (s : Layout k) : Finset (Fin k) := Finset.univ.filter (fun i => s.active i = true)

/-- Install the selected adjoints as parameter-independent paper shape fields. -/
def withAdjointData (s : Layout k) (w : Tensor (Data s)) (D : CellLayerData k C nE nM) :
    CellLayerData k C nE nM :=
  let Z := decode s w
  {D with cert := {D.cert with
    adjointSet := activeSet s
    adjoint := fun j _ => shapeInfoField Z.params (Z.field j)}}

attribute [local irreducible] Region.Mem

private theorem fieldCheck_mem (c : Chart) (rs : List Member) (off : ℕ) (w : Tensor (Vec n))
    (ε : Tensor R0) (h : (fieldCheck c rs off n).Mem w (.cons ε .nil)) :
    (ProfileField.certificate c rs).conclusion.Mem (readField c rs off w) (.cons ε .nil) := by
  unfold fieldCheck Region.Mem at h
  unfold Region.Mem
  rw [TensorMap.pipeMaps_eval] at h
  exact h

private theorem folded_checks (s : Layout k) (w : Tensor (Data s)) (ε : Tensor R0)
    (is : List (Fin k)) (h : (is.foldr
      (fun i rest => (fieldCheck s.chart (s.members i) (s.offset i) _).inter rest)
      (fieldCheck s.chart [] (common s.chart) _)).Mem w (.cons ε .nil)) :
    (ProfileField.certificate s.chart []).conclusion.Mem (chartData s w) (.cons ε .nil) ∧
      ∀ i ∈ is, (ProfileField.certificate s.chart (s.members i)).conclusion.Mem
        (fieldData s w i) (.cons ε .nil) := by
  induction is with
  | nil => exact ⟨fieldCheck_mem _ _ _ _ _ h, by simp⟩
  | cons i is ih =>
    have checks := (Region.inter_mem _ _ _ _).mp h
    obtain ⟨base, fields⟩ := ih checks.2
    refine ⟨base, fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | rest
    · exact fieldCheck_mem _ _ _ _ _ checks.1
    · exact fields j rest

private theorem blocks (s : Layout k) (w : (certificate s).witness) (ε : Tensor R0) (he : ∀ u, 0 < ε u) :
    (orderCheck s).Mem w.val (.cons ε .nil) ∧
    (ProfileField.certificate s.chart []).conclusion.Mem (chartData s w.val) (.cons ε .nil) ∧
    ∀ i ∈ activeSet s, (ProfileField.certificate s.chart (s.members i)).conclusion.Mem
      (fieldData s w.val i) (.cons ε .nil) := by
  have pre : (certificate s).premise.Mem w.val (.cons ε .nil) := by
    unfold Region.Mem
    exact ⟨he,trivial⟩
  have pass := w.property _ pre
  simp only [certificate, Region.inter_mem] at pass
  obtain ⟨base, fields⟩ := folded_checks s w.val ε _ pass.2
  exact ⟨pass.1, base, fun i hi => fields i (List.mem_filter.mpr
    ⟨List.mem_finRange i, (Finset.mem_filter.mp hi).2⟩)⟩

/-- The common header is checked even for an empty active set. -/
def chartWitness (s : Layout k) (w : (certificate s).witness) : (ProfileField.certificate s.chart []).witness := by
  refine ⟨chartData s w.val, ?_⟩
  intro xs
  cases xs with | cons ε tail =>
  cases tail
  intro hp
  unfold Region.Mem at hp
  exact (blocks s w ε hp.1).2.1

/-- An active field uses the checked chart prefix and its own checked jets. -/
def fieldWitness (s : Layout k) (w : (certificate s).witness) (i : Fin k) (hi : i ∈ activeSet s) :
    (ProfileField.certificate s.chart (s.members i)).witness := by
  refine ⟨fieldData s w.val i, ?_⟩
  intro xs
  cases xs with | cons ε tail =>
  cases tail
  intro hp
  unfold Region.Mem at hp
  exact (blocks s w ε hp.1).2.2 i hi

private theorem member_orders (s : Layout k) (w : (certificate s).witness)
    (i : Fin k) (hi : i ∈ activeSet s) (r : Member) (hr : r ∈ s.members i) : 3 ≤ highOrder r := by
  have pass := (blocks s w (fun _ => 1) (fun _ => zero_lt_one)).1
  let cond := ∀ j : Fin k, s.active j = true → (s.members j).all (fun a => decide (3 ≤ highOrder a)) = true
  have orders : cond := by
    by_contra h
    unfold Region.Mem at pass
    have pos := pass.1 (fun e => Fin.elim0 e)
    let test : Step [Data s,R0] R0 := ∑ᵀ over [] => if cond then 1 else 0
    change 0 < test.eval (.cons w.val (.cons (fun _ => 1) .nil)) (fun e => Fin.elim0 e) at pos
    simp only [test,ite_eq_right h] at pos
    exact (lt_irrefl (0 : ℝ)) pos
  have all := orders i (Finset.mem_filter.mp hi).2
  simpa using (List.all_eq_true.mp all) r hr

private theorem highOrder_model (J : GivenJetData) (hJ : ∀ r ∈ J.keys, 3 ≤ (J.data r).highOrder)
    (r : FieldKey) (hr : r ∈ J.model.keys) : 3 ≤ (J.model.amp r).highOrder := by
  change 3 ≤ (closureAmp J.keys (fun k => (J.data k).toAmp) r).highOrder
  unfold closureAmp
  split_ifs with rep neg flip
  · exact hJ _ rep
  · exact hJ _ neg
  · exact hJ _ flip
  · obtain h | h | h | h := in_representatives hr
    · contradiction
    · contradiction
    · contradiction
    · exact hJ _ h

private theorem representative_order (c : Chart) (rs : List Member)
    (v : (ProfileField.certificate c rs).witness) (r : Member) (hr : r ∈ rs) :
    ((givenJets c rs v.val).data r.paperKey).highOrder = highOrder r := by
  obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp hr
  rw [givenJets_at]
  cases r <;> rfl

/-- The order test on representatives bounds every member of the decoded
orbit closure, including keys fixed by a symmetry. -/
theorem highOrder_of_witness (s : Layout k) (w : (certificate s).witness)
    (i : Fin k) (hi : i ∈ activeSet s) (κ : FieldKey) (hκ : κ ∈ ((decode s w.val).field i).keys) :
    3 ≤ (((decode s w.val).field i).amp κ).highOrder := by
  refine highOrder_model _ (fun key hk => ?_) κ hκ
  simp only [givenJets_keys, List.mem_toFinset, List.mem_map] at hk
  obtain ⟨r,hr,rfl⟩ := hk
  have jets := representative_order s.chart (s.members i) (fieldWitness s w i hi) r hr
  exact jets.symm ▸ member_orders s w i hi r hr

/-- Recover the full paper adjoint shape entry from the finite certificate.
The ambient azimuthal order is shared with the other decoded fields. -/
theorem isAdjointShapeEntry_of_witness
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (s : Layout k) (w : (certificate s).witness) (D : CellLayerData k C nE nM)
    (azimuth : ProfileKey.azimuthOrder = D.azimuthOrder) :
    IsAdjointShapeEntry (withAdjointData s w.val D) (decode s w.val) where
  params_valid := shapeParams_valid _ _ (chartWitness s w)
  azimuth_eq := azimuth
  field_valid i hi := regularity _ (isGivenJetData_of_witness _ _ (fieldWitness s w i hi))
  highOrder_ge := highOrder_of_witness s w
  adjoint_eq := fun _ _ _ => rfl

end
end AlpogeBuckmaster.Translation.AdjointShape
