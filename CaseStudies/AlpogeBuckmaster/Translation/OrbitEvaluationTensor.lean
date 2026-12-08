import Translation.OrbitEvaluation
import Auxiliary.ShiftPoints

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open private localValue one sumFrom from Certificate.ProfileField
noncomputable section

private def gate (j i : Fin 3) : ℝ := ((if (j.val : ℤ)-i.val=0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_eq (j i : Fin 3) : gate j i = if j=i then 1 else 0 := by
  simp [gate, sub_eq_zero,Fin.ext_iff.symm,apply_ite]

private theorem sum_one (i : Fin 3) (f : Fin 3 → ℝ) :
    ∑ j : Coord [3], f (j 0) * gate i (j 0) = f i := by
  rw [sumVector]
  change (∑ j : Fin 3, f j * gate i j) = _
  simp [gate_eq,mul_ite]

private theorem sum_two (i : Fin 3) (f : Fin 3 → Fin 3 → ℝ) :
    ∑ j : Coord [3], ∑ k : Coord [3], f (j 0) (k 0) * gate i (j 0) * gate i (k 0) = f i i := by
  simp_rw [sumVector]
  change (∑ j : Fin 3, ∑ k : Fin 3, f j k * gate i j * gate i k) = _
  simp [gate_eq,mul_ite]

private theorem gate_sign (i : Fin 3) : 2 * gate i 0 - 1 = frameSign i := by
  by_cases h : i=0 <;> norm_num [gate_eq,frameSign,h]


/-- The complex tensor map before conjugate pairs and flipped values are added. -/
def representativeValue (c : Chart) (r : Member) :
    TensorMap [r.localData c,Vec c.parameters,R0,Vec 3] [ProfileKey.C3] :=
  match r with
  | .nonaxis g k hm hr hp => ProfileKey.evaluate (layout c g) k hm hr hp
  | .axis g h l j ht hx => ProfileKey.axisEvaluate (layout c g) c.originDegree h l j c.wholeOrigin ht hx

def memberInputs (c : Chart) (r : Member) (w : Tensor (r.localData c))
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) :
    Tuple Tensor [r.localData c,Vec c.parameters,R0,Vec 3] :=
  .cons w (.cons q (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil)))

private theorem singleton_repr {T : TensorTy} (a : Tuple Tensor [T]) :
    a = .cons (a.get .here) .nil := by
  cases a with | cons v t => cases t; rfl

private theorem vecCoord_eta (u : Coord [3]) : vecCoord (u 0) = u := by
  funext k
  exact Fin.cases rfl (fun j => Fin.elim0 j) k

private theorem axisOrbit_eval (s : ProfileKey.Layout) (d high : ℕ) (l j : ℤ) (whole : Bool) (ht hx)
    (inputs : Tuple Tensor [ProfileKey.AxisData s d,Vec s.parameters,R0,Vec 3]) (i : Fin 3) :
    let v := ((ProfileKey.axisEvaluate s d high l j whole ht hx).eval inputs).get .here
    ((ProfileKey.axisOrbit s d high l j whole ht hx).eval inputs).get .here (vecCoord i) =
      if l=0 ∧ j=0 then (v (vecCoord i)).re else 2*(v (vecCoord i)).re := by
  dsimp only
  rw [ProfileKey.axisOrbit,TensorMap.pipeMaps_eval]
  generalize (ProfileKey.axisEvaluate s d high l j whole ht hx).eval inputs = a
  rw [singleton_repr a]
  let v := a.get .here
  by_cases fixed : l=0 ∧ j=0
  · simp only [ite_eq_left fixed]
    change (∑ u : Coord [3], (v u).re * gate i (u 0)) = (v (vecCoord i)).re
    simpa only [vecCoord_eta] using sum_one i (fun n => (v (vecCoord n)).re)
  · simp only [ite_eq_right fixed]
    change (∑ u : Coord [3], 2*(v u).re * gate i (u 0)) = 2*(v (vecCoord i)).re
    simpa only [vecCoord_eta] using sum_one i (fun n => 2*(v (vecCoord n)).re)

private theorem nonaxisOrbit_eval (s : ProfileKey.Layout) (k : ProfileKey.Key) (hm hr hp)
    (w : Tensor (ProfileKey.Data s)) (q : Tensor (Vec s.parameters)) (σ : ℝ) (y : Space) (i : Fin 3) :
    let inputs (y : Space) : Tuple Tensor [ProfileKey.Data s,Vec s.parameters,R0,Vec 3] :=
      .cons w (.cons q (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil)))
    let v (y : Space) := ((ProfileKey.evaluate s k hm hr hp).eval (inputs y)).get .here
    ((ProfileKey.nonaxisOrbit s k hm hr hp).eval (inputs y)).get .here (vecCoord i) =
      if 2*k.timeLabel = k.azimuth ∧ k.phaseIndex = 0 then 2*(v y (vecCoord i)).re
      else 2*((v y (vecCoord i)).re + frameSign i * (v (flipPoint y) (vecCoord i)).re) := by
  dsimp only
  by_cases fixed : 2*k.timeLabel = k.azimuth ∧ k.phaseIndex = 0
  · simp only [ProfileKey.nonaxisOrbit,ite_eq_left fixed,TensorMap.pipeMaps_eval]
    generalize (ProfileKey.evaluate s k hm hr hp).eval
      (.cons w (.cons q (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil)))) = a
    rw [singleton_repr a]
    let v := a.get .here
    change (∑ u : Coord [3], 2*(v u).re * gate i (u 0)) = 2*(v (vecCoord i)).re
    simpa only [vecCoord_eta] using sum_one i (fun n => 2*(v (vecCoord n)).re)
  · simp only [ProfileKey.nonaxisOrbit,ite_eq_right fixed,
      TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval]
    let rot : Tensor (Vec 3) := fun u =>
      ∑ a : Coord [3], (2*gate (u 0) 0-1) * y (a 0) * gate (u 0) (a 0)
    have rot_eq : rot = ShiftEnclosure.vectorTensor (flipPoint y) := by
      funext u
      show (∑ a : Coord [3], (2*gate (u 0) 0-1) * y (a 0) * gate (u 0) (a 0)) = flipPoint y (u 0)
      rw [sum_one (u 0) (fun j => (2*gate (u 0) 0-1) * y j),gate_sign,flipPoint_apply]
    let E : TensorMap [ProfileKey.Data s,Vec s.parameters,R0,Vec 3] [ProfileKey.C3] :=
      ProfileKey.evaluate s k hm hr hp
    let I (v : Tensor (Vec 3)) : Tuple Tensor [ProfileKey.Data s,Vec s.parameters,R0,Vec 3] :=
      .cons w (.cons q (.cons (fun _ => σ) (.cons v .nil)))
    let combine : TensorMap [ProfileKey.C3,ProfileKey.C3] [Vec 3] :=
      tensorMap [a,b] =>
        letTensor out : Vec 3 := ∑ᵀ (j) over [a[j] as u,b[j] as v] =>
          2*(u.re + (2*δ[j, 0]-1)*v.re);
        yieldTensors [out]
    change (combine.eval ((E.eval (I (ShiftEnclosure.vectorTensor y))).append (E.eval (I rot)))).get
      .here (vecCoord i) = 2*(((E.eval (I (ShiftEnclosure.vectorTensor y))).get .here (vecCoord i)).re +
        frameSign i * (((E.eval (I (ShiftEnclosure.vectorTensor (flipPoint y)))).get .here (vecCoord i)).re))
    rw [rot_eq]
    generalize E.eval (I (ShiftEnclosure.vectorTensor y)) = a
    generalize E.eval (I (ShiftEnclosure.vectorTensor (flipPoint y))) = b
    rw [singleton_repr a,singleton_repr b]
    let u := a.get .here
    let v := b.get .here
    change (∑ a : Coord [3], ∑ b : Coord [3],
        2*((u a).re + (2*gate i 0-1)*(v b).re) * gate i (a 0) * gate i (b 0)) =
      2*((u (vecCoord i)).re + frameSign i * (v (vecCoord i)).re)
    simpa only [vecCoord_eta,gate_sign] using sum_two i (fun a b =>
      2*((u (vecCoord a)).re + (2*gate i 0-1)*(v (vecCoord b)).re))

/-- A representative's point map evaluates the paper sum over precisely its
orbit once the complex representative and its symmetries are identified. -/
theorem localValue_eval (c : Chart) (r : Member) (w : Tensor (r.localData c))
    (q : Tensor (Vec c.parameters)) (P : ShapeParams) (D : TimeFieldData)
    (σ : ℝ) (y : Space) (i : Fin 3)
    (rep : ∀ x, ((representativeValue c r).eval (memberInputs c r w q σ x)).get .here (vecCoord i) =
      keyVector P r.paperKey (D.amp r.paperKey) σ x i)
    (neg : ∀ k ∈ keyOrbit r.paperKey,
      (keyVector P k.negKey (D.amp k.negKey) σ y i).re = (keyVector P k (D.amp k) σ y i).re)
    (flip : (keyVector P r.paperKey.flipKey (D.amp r.paperKey.flipKey) σ y i).re =
      frameSign i * (keyVector P r.paperKey (D.amp r.paperKey) σ (flipPoint y) i).re) :
    ((localValue c r).eval (memberInputs c r w q σ y)).get .here (vecCoord i) =
      ∑ k ∈ keyOrbit r.paperKey, (keyVector P k (D.amp k) σ y i).re := by
  rw [sum_keyOrbit r.paperKey _ neg]
  cases r with
  | nonaxis g k hm hr hp =>
    let r := Member.nonaxis g k hm hr hp
    let V (x : Space) := ((representativeValue c r).eval (memberInputs c r w q σ x)).get .here (vecCoord i)
    have he : ((localValue c r).eval (memberInputs c r w q σ y)).get .here (vecCoord i) =
      if 2*k.timeLabel = k.azimuth ∧ k.phaseIndex = 0 then 2*(V y).re
      else 2*((V y).re + frameSign i * (V (flipPoint y)).re) :=
      nonaxisOrbit_eval (layout c g) k hm hr hp w q σ y i
    refine he.trans ?_
    change (if 2*k.timeLabel = k.azimuth ∧ k.phaseIndex = 0 then 2*(V y).re
      else 2*((V y).re + frameSign i * (V (flipPoint y)).re)) = _
    have hk : r.paperKey.label.1 ≠ 0 := hm
    rw [ite_eq_right hk]
    have hv (x : Space) : V x = keyVector P r.paperKey (D.amp r.paperKey) σ x i := rep x
    change _ = if 2*k.timeLabel = k.azimuth ∧ k.phaseIndex = 0 then
        2*(keyVector P r.paperKey (D.amp r.paperKey) σ y i).re
      else 2*((keyVector P r.paperKey (D.amp r.paperKey) σ y i).re +
        (keyVector P r.paperKey.flipKey (D.amp r.paperKey.flipKey) σ y i).re)
    rw [hv y,hv (flipPoint y),flip]
  | axis g high l j ht hx =>
    let r := Member.axis g high l j ht hx
    refine (axisOrbit_eval (layout c g) c.originDegree high l j c.wholeOrigin ht hx
      (memberInputs c r w q σ y) i).trans ?_
    change (if l=0 ∧ j=0 then
        (((representativeValue c r).eval (memberInputs c r w q σ y)).get .here (vecCoord i)).re
      else 2*(((representativeValue c r).eval (memberInputs c r w q σ y)).get .here (vecCoord i)).re) = _
    rw [rep y]
    rfl

private theorem one_eval (c : Chart) (r : Member) (offset : ℕ) (w : Tensor (Vec n))
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) (i : Fin 3) :
    ((one c r offset).eval
      (.cons w (.cons q (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil))))).get .here
        (vecCoord i) =
      ((localValue c r).eval (memberInputs c r
        ((gather c r offset (.here : Slot [Vec n] _)).eval (.cons w .nil)) q σ y)).get .here
        (vecCoord i) := by
  rw [one,TensorMap.pipeMaps_eval]
  rfl

private theorem sumFrom_eval (c : Chart) (rs : List Member) (offset : ℕ) (w : Tensor (Vec n))
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) (i : Fin 3) (F : Member → ℝ)
    (value : ∀ (pre : List Member) (r : Member) (post : List Member), rs = pre ++ r::post →
      ((localValue c r).eval (memberInputs c r
        ((gather c r (offset + (pre.map Member.width).sum) (.here : Slot [Vec n] _)).eval
          (.cons w .nil)) q σ y)).get .here (vecCoord i) = F r) :
    ((sumFrom c n offset rs).eval
      (.cons w (.cons q (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil))))).get .here
        (vecCoord i) = (rs.map F).sum := by
  induction rs generalizing offset with
  | nil => rw [sumFrom]; rfl
  | cons r rs ih =>
    let inputs : Tuple Tensor [Vec n,Vec c.parameters,R0,Vec 3] :=
      .cons w (.cons q (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil)))
    let a := ((one c r offset).eval inputs).get .here
    let b := ((sumFrom c n (offset+r.width) rs).eval inputs).get .here
    have sum_eq : ((sumFrom c n offset (r::rs)).eval inputs).get .here (vecCoord i) =
      a (vecCoord i) + b (vecCoord i) := by
      rw [sumFrom,TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval]
      dsimp only [a,b]
      generalize (one c r offset).eval inputs = atensor
      generalize (sumFrom c n (offset+r.width) rs).eval inputs = btensor
      rw [singleton_repr atensor,singleton_repr btensor]
      let u := atensor.get .here
      let v := btensor.get .here
      change (∑ a : Coord [3], ∑ b : Coord [3],
        (u a + v b) * gate i (a 0) * gate i (b 0)) = u (vecCoord i) + v (vecCoord i)
      simpa only [vecCoord_eta] using sum_two i (fun j k => u (vecCoord j) + v (vecCoord k))
    change ((sumFrom c n offset (r::rs)).eval inputs).get .here (vecCoord i) = F r + (rs.map F).sum
    rw [sum_eq]
    have ah : a (vecCoord i) = F r := by
      rw [show a (vecCoord i) = _ from one_eval c r offset w q σ y i]
      simpa only [List.map_nil,List.sum_nil,Nat.add_zero] using value [] r rs rfl
    have bh : b (vecCoord i) = (rs.map F).sum := by
      apply ih (offset+r.width)
      intro pre m post h
      simpa only [List.map_cons,List.sum_cons,Nat.add_assoc] using
        value (r::pre) m post (by simpa only [List.cons_append] using congrArg (r::·) h)
    rw [ah,bh]

private theorem paperKeys_nodup (c : Chart) (rs : List Member) (w : (certificate c rs).witness) :
    (rs.map Member.paperKey).Nodup := by
  change (rs.map Member.paperKey).Pairwise (· ≠ ·)
  rw [List.pairwise_map]
  apply (witness_disjoint c rs w).imp
  intro a b disj e
  have h := congrArg (fun k : FieldKey => (k.label.1,k.label.2,k.phaseIndex)) e
  change a.label = b.label at h
  apply disj
  rw [h]
  rcases b.label with ⟨_,_,_⟩
  simp [orbit]

private theorem list_sum_eq (rs : List Member) (h : (rs.map Member.paperKey).Nodup)
    (F : FieldKey → ℝ) :
    (rs.map (fun r => F r.paperKey)).sum = ∑ k ∈ (rs.map Member.paperKey).toFinset, F k := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.nodup_cons] at h
    simp only [List.map_cons,List.sum_cons,List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using h.1), ih h.2]

/-- The outer tensor sum uses the same representative order and amplitudes as
the decoded paper field. This lemma separates the finite assembly from the
pointwise identities for the complex representative curves. -/
theorem evaluate_shapeInfoField_of_representatives (c : Chart) (rs : List Member)
    (w : (certificate c rs).witness) (q : Tensor (Vec c.parameters)) (P : ShapeParams)
    (σ : ℝ) (y : Space) (i : Fin 3)
    (rep : ∀ (pre : List Member) (r : Member) (post : List Member), rs = pre++r::post → ∀ x,
      ((representativeValue c r).eval (memberInputs c r
        ((gather c r (common c + (pre.map Member.width).sum) (.here : Slot [Data c rs] _)).eval
          (.cons w.val .nil)) q σ x)).get .here (vecCoord i) =
        keyVector P r.paperKey ((givenJets c rs w.val).model.amp r.paperKey) σ x i)
    (neg : ∀ k ∈ (givenJets c rs w.val).model.keys,
      (keyVector P k.negKey ((givenJets c rs w.val).model.amp k.negKey) σ y i).re =
        (keyVector P k ((givenJets c rs w.val).model.amp k) σ y i).re)
    (flip : ∀ k ∈ (givenJets c rs w.val).model.keys,
      (keyVector P k.flipKey ((givenJets c rs w.val).model.amp k.flipKey) σ y i).re =
        frameSign i * (keyVector P k ((givenJets c rs w.val).model.amp k) σ (flipPoint y) i).re) :
    ((evaluate c rs).eval
      (.cons w.val (.cons q (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil))))).get .here
        (vecCoord i) =
      shapeInfoField P (givenJets c rs w.val).model σ y i := by
  let J := givenJets c rs w.val
  let F (k : FieldKey) := ∑ u ∈ keyOrbit k, (keyVector P u (J.model.amp u) σ y i).re
  rw [shapeInfoField_sum_keyOrbit J P σ y i (givenJets_one_per_orbit c rs w)]
  change _ = ∑ k ∈ J.keys, F k
  rw [show J.keys = (rs.map Member.paperKey).toFinset from givenJets_keys c rs w.val,
    ← list_sum_eq rs (paperKeys_nodup c rs w) F]
  unfold evaluate
  apply sumFrom_eval c rs (common c) w.val q σ y i (fun r => F r.paperKey)
  intro pre r post e
  have hr : r.paperKey ∈ J.keys := by
    rw [show J.keys = (rs.map Member.paperKey).toFinset from givenJets_keys c rs w.val]
    simp [e]
  have inModel (k : FieldKey) (hk : k ∈ keyOrbit r.paperKey) : k ∈ J.model.keys := by
    change k ∈ orbitClosure J.keys
    rw [orbitClosure_biUnion]
    exact Finset.mem_biUnion.mpr ⟨r.paperKey,hr,hk⟩
  have hr' : r.paperKey ∈ J.model.keys := by
    apply inModel
    simp [keyOrbit]
  exact localValue_eval c r _ q P J.model σ y i (rep pre r post e)
    (fun k hk => neg k (inModel k hk)) (flip r.paperKey hr')

end
end AlpogeBuckmaster.Translation.ProfileField
