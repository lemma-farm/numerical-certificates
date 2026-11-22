import Auxiliary.ProfilePhase

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode
noncomputable section

/-- Nonaxis keys end after their two jet tables. Axis keys also carry their
axis coefficient in the payload and a copy of the common origin polynomial. -/
theorem localSize_eq (c : Chart) (r : Member) :
    r.localSize c = header c + r.width + (match r with | .axis .. => c.originDegree+2 | _ => 0) := by
  cases r with
  | nonaxis g k hm hr hp =>
    let a := (JetSpline.Data g.radialT g.radialX).shape.head!
    let b := (JetSpline.Data g.polarT g.polarX).shape.head!
    change header c + a + b = header c + (a + b + 0) + 0
    omega
  | axis g high time phase ht hx =>
    let a := (JetSpline.Data g.radialT g.radialX).shape.head!
    let b := (JetSpline.Data g.polarT g.polarX).shape.head!
    change header c + a + b + 3 + (c.originDegree+1) = header c + (a + b + 2) + (c.originDegree+2)
    omega

/-- Physical source index for a local coordinate. Only the middle segment
depends on the representative's position in the field. -/
def sourceIndex (c : Chart) (r : Member) (offset i : ℕ) :=
  if i < header c then i else if i < header c+r.width then offset+(i-header c)
  else header c+(i-(header c+r.width))

private def gate (a b : ℤ) : ℝ := ((if a-b=0 then 1 else 0 : ℤ) : ℝ)

private theorem pick (v : Tensor (Vec n)) (j : Fin n) :
    (∑ u : Coord [n], gate (u 0).val j.val * v u) = v (vecCoord j) := by
  rw [sumVector]
  change (∑ a : Fin n, gate a.val j.val*v (vecCoord a)) = _
  have sel (a : Fin n) : gate a.val j.val = if a=j then 1 else 0 := by
    by_cases e : a=j <;> simp [gate,sub_eq_zero,e,Fin.ext_iff.symm]
  simp [sel,ite_mul]

private def flag (i cut n : ℕ) : ℤ :=
  if ((i : ℤ)+n-cut)/n=0 then 1 else 0

private theorem flag_eq {i cut n : ℕ} (hi : i < n) (hc : cut ≤ n) :
    flag i cut n = if i < cut then 1 else 0 := by
  have hn : 0 < (n : ℤ) := by omega
  have h : ((i : ℤ)+n-cut)/n=0 ↔ i<cut := by
    constructor
    · intro h
      have hh := (Int.ediv_lt_iff_lt_mul hn).mp (show ((i:ℤ)+n-cut)/n < 1 by omega)
      omega
    · intro h; exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  simp only [flag,h]

theorem gather_entry (c : Chart) (r : Member) (offset : ℕ) (w : Slot Γ (Vec total)) (env : Tuple Tensor Γ)
    (i : Fin (r.localSize c)) (j : Fin total) (hj : sourceIndex c r offset i.val = j.val) :
    (gather c r offset w).eval env (vecCoord i) = env.get w (vecCoord j) := by
  let h := header c
  let stop := h+r.width
  let n := r.localSize c
  have hs : stop ≤ n := by rw [show n = _ from localSize_eq c r]; exact Nat.le_add_right _ _
  have hh : h ≤ stop := Nat.le_add_right _ _
  change (∑ u : Coord [total], gate (u 0).val ((i.val : ℤ) +
    ((flag i.val stop n - flag i.val h n)*((offset:ℤ)-h)+(1-flag i.val stop n)*((h:ℤ)-stop))) *
    env.get w u) = _
  rw [flag_eq i.isLt hs,flag_eq i.isLt (hh.trans hs)]
  have index : (i.val : ℤ) + (((if i.val<stop then 1 else 0)-(if i.val<h then 1 else 0))*((offset:ℤ)-h)
      +(1-(if i.val<stop then 1 else 0))*((h:ℤ)-stop)) = j.val := by
    change (if i.val<h then i.val else if i.val<stop then offset+(i.val-h) else h+(i.val-stop)) = j.val at hj
    by_cases a : i.val<h
    · simp [a,a.trans_le hh] at hj ⊢
      exact_mod_cast hj
    · by_cases b : i.val<stop <;> simp [a,b] at hj ⊢ <;> omega
  rw [index]
  exact pick _ _

/-- The offset is the sum of widths of the preceding representatives, so
every valid local coordinate has a source in the packed field. -/
def memberData (c : Chart) (pre : List Member) (r : Member) (post : List Member)
    (w : Tensor (Data c (pre++r::post))) : Tensor (r.localData c) :=
  (gather c r (common c+(pre.map Member.width).sum) (.here : Slot [Data c (pre++r::post)] _)).eval (.cons w .nil)

private theorem localSize_le (c : Chart) (r : Member) :
    r.localSize c ≤ header c + r.width + (c.originDegree+2) := by
  rw [localSize_eq]
  cases r <;> simp

theorem sourceIndex_lt (c : Chart) (pre : List Member) (r : Member) (post : List Member) (i : Fin (r.localSize c)) :
    sourceIndex c r (common c+(pre.map Member.width).sum) i.val < (Data c (pre++r::post)).shape.head! := by
  change _ < common c + ((pre++r::post).map Member.width).sum
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  have hi := i.isLt
  have size := localSize_le c r
  unfold sourceIndex common
  split <;> first | omega | split <;> omega

theorem memberData_entry (c : Chart) (pre : List Member) (r : Member) (post : List Member)
    (w : Tensor (Data c (pre++r::post))) (i : Fin (r.localSize c)) :
    memberData c pre r post w (vecCoord i) =
      w (vecCoord ⟨_,sourceIndex_lt c pre r post i⟩) :=
  gather_entry c r _ (.here : Slot [Data c (pre++r::post)] _) (.cons w .nil) i _ rfl

attribute [local irreducible] Region.Mem

private theorem selectedChecks (c : Chart) (pre : List Member) (r : Member) (post : List Member)
    (offset : ℕ) (w : Tensor (Vec n)) (ε : Tensor R0)
    (h : (allFrom c n offset (pre++r::post)).Mem w (.cons ε .nil)) :
    (rules c r).conclusion.Mem
      ((gather c r (offset+(pre.map Member.width).sum) (.here : Slot [Vec n] _)).eval (.cons w .nil))
      (.cons ε .nil) := by
  induction pre generalizing offset with
  | nil =>
    simp only [List.nil_append,allFrom,Region.inter_mem] at h
    have head := h.1
    unfold Region.Mem at head ⊢
    change allPositive _ ((TensorMap.pipeMaps _ _).eval _) at head
    rw [TensorMap.pipeMaps_eval] at head
    simp only [List.map_nil,List.sum_nil,Nat.add_zero]
    exact head
  | cons a rest ih =>
    simp only [List.cons_append,allFrom,Region.inter_mem] at h
    simpa only [List.map_cons,List.sum_cons,Nat.add_assoc] using ih _ h.2

private theorem positive_slack (c : Chart) (r : Member) (v : Tensor (r.localData c)) (ε : Tensor R0)
    (h : (rules c r).premise.Mem v (.cons ε .nil)) : ∀ o, 0 < ε o := by
  unfold Region.Mem at h
  cases r with
  | axis => exact h.1
  | nonaxis g k hm hr hp =>
    change allPositive _ ((ProfileKey.nonaxisCertificate (layout c g) k hm hr hp).premise.residuals.eval _) at h
    dsimp only [ProfileKey.nonaxisCertificate] at h
    by_cases z : 2*k.timeLabel=k.azimuth ∧ k.phaseIndex=0
    · rw [ite_eq_left z] at h; exact h.1
    · rw [ite_eq_right z] at h; exact h.1

/-- At any list position, the very tensor gathered by the field evaluator
satisfies the appropriate axis or nonaxis certificate for every test. -/
def memberWitness (c : Chart) (pre : List Member) (r : Member) (post : List Member)
    (w : (certificate c (pre++r::post)).witness) : (rules c r).witness := by
  refine ⟨memberData c pre r post w.val,?_⟩
  intro xs
  cases xs with | cons ε xs =>
  cases xs
  intro hp
  have he := positive_slack _ _ _ _ hp
  have precond : (certificate c (pre++r::post)).premise.Mem w.val (.cons ε .nil) := by
    unfold Region.Mem; exact ⟨he,trivial⟩
  have h := w.property _ precond
  simp only [certificate,Region.inter_mem] at h
  exact selectedChecks c pre r post _ _ _ h.2.2

end
end AlpogeBuckmaster.Translation.ProfileField
