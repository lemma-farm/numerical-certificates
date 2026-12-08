import Certificate.MirrorKnotMask
import Translation.OrbitEvaluation
import Translation.OriginShape
import Translation.MovedKeyPhaseParams
import Translation.VelocityChartAE
import Auxiliary.ShiftPoints
import Translation.FourierReference
import Translation.ProfileChart

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode ShiftEnclosure
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellCert.GivenFields (Spline heightRatio)
open Breakdown.CellReduction.Instantiation (movedParams)
open private nonzeroFactor productMask allFactors sphereFactor coneFactor splineFactors splineMask
  gridMask memberMask memberAt memberFactors knotGeometry from Certificate.MirrorKnotMask
open private unusedJet jetAt from Translation.FieldKeys
open private neg_neg_key flip_flip_key neg_flip_key from Translation.OrbitEvaluation
noncomputable section
open Classical
set_option maxHeartbeats 800000

private abbrev reflPlane (p : ℝ × ℝ) := (p.1, -p.2)

private def OutsideSpline (P : ShapeParams) (p : ℝ × ℝ) (S : Spline) : Prop :=
  p ∉ splineKnots P S ∧ reflPlane p ∉ splineKnots P S

private def OutsideKey (P : ShapeParams) (p : ℝ × ℝ) (A : KeyAmp) : Prop :=
  OutsideSpline P p A.radial ∧ OutsideSpline P p A.polar ∧
    OutsideSpline P p A.stream ∧ OutsideSpline P p A.swirl

private theorem outsideKey_iff (P : ShapeParams) (p : ℝ × ℝ) (A : KeyAmp) :
    OutsideKey P p A ↔ p ∉ keyKnots P A ∧ reflPlane p ∉ keyKnots P A := by
  simp only [OutsideKey, OutsideSpline, keyKnots, Set.mem_union]
  tauto

private theorem outsideSpline_conj (P : ShapeParams) (p : ℝ × ℝ) (S : Spline) :
    OutsideSpline P p S.conj ↔ OutsideSpline P p S := Iff.rfl

private theorem outsideSpline_reflect (P : ShapeParams) (p : ℝ × ℝ) (S : Spline) (odd : Bool) :
    OutsideSpline P p (reflectSpline odd S) ↔ OutsideSpline P p S := by
  have pn : planeNorm (reflPlane p) = planeNorm p := by simp [planeNorm]
  simp only [OutsideSpline, splineKnots, reflectSpline, Set.mem_union, sphereKnots, coneKnots,
    Set.mem_ofPred_eq, List.mem_reverse, List.mem_map, exists_exists_and_eq_and, pn]
  have h (z b r : ℝ) : z = -b*r ↔ -z = b*r := by constructor <;> intro h <;> linarith
  simp only [h, neg_neg, not_or]
  tauto

private theorem outsideKey_conj (P : ShapeParams) (p : ℝ × ℝ) (A : KeyAmp) :
    OutsideKey P p A.conj ↔ OutsideKey P p A := by
  simp only [OutsideKey, KeyAmp.conj, outsideSpline_conj]

private theorem outsideKey_reflect (P : ShapeParams) (p : ℝ × ℝ) (A : KeyAmp) :
    OutsideKey P p A.reflect ↔ OutsideKey P p A := by
  simp only [OutsideKey, KeyAmp.reflect, outsideSpline_reflect]

private theorem outside_model_keys (P : ShapeParams) (p : ℝ × ℝ) (J : GivenJetData) :
    (∀ k ∈ J.model.keys, OutsideKey P p (J.model.amp k)) ↔
      (∀ k ∈ J.keys, OutsideKey P p (J.data k).toAmp) := by
  classical
  constructor
  · intro h k hk
    rw [← model_amp_repr J k hk]
    exact h k (by change k ∈ orbitClosure J.keys; simp [orbitClosure, hk])
  · intro h k hk
    change k ∈ orbitClosure J.keys at hk
    change OutsideKey P p (closureAmp J.keys (fun a => (J.data a).toAmp) k)
    unfold closureAmp
    split
    · exact h _ ‹_›
    split
    · exact (outsideKey_conj ..).mpr (h _ ‹_›)
    split
    · exact (outsideKey_reflect ..).mpr (h _ ‹_›)
    rw [outsideKey_reflect, outsideKey_conj]
    apply h
    simp only [orbitClosure, Finset.mem_union, Finset.mem_image] at hk
    rcases hk with (((e|⟨a,ha,rfl⟩)|⟨a,ha,rfl⟩)|⟨a,ha,rfl⟩)
    · contradiction
    · rw [neg_neg_key] at *
      contradiction
    · rw [flip_flip_key] at *
      contradiction
    · rwa [neg_flip_key, flip_flip_key, neg_neg_key]

private abbrev scalar (a : ℝ) : Tensor R0 := fun _ => a

private def knotInputs (w : Tensor (Vec n)) (r z L : ℝ) : Tuple Tensor [Vec n,R0,R0,R0] :=
  .cons w (.cons (scalar r) (.cons (scalar z) (.cons (scalar L) .nil)))

private theorem productMask_eval (a b : TensorMap Γ [R0]) (env : Tuple Tensor Γ) (o : Coord []) :
    ((productMask a b).eval env).get .here o =
      (a.eval env).get .here o * (b.eval env).get .here o := by
  rw [productMask, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  generalize a.eval env = aa
  generalize b.eval env = bb
  cases aa with
  | cons u us =>
    cases us
    cases bb with
    | cons v vs =>
      cases vs
      change (∑ i : Coord [], ∑ j : Coord [], u i * v j) = _
      have eq (i : Coord []) : i = o := funext (fun j => Fin.elim0 j)
      simp [eq, Coord, Tuple.get]

private theorem allFactors_eval (f : α → TensorMap [Vec n,R0,R0,R0] [R0]) (js : List α) (env : Tuple Tensor [Vec n,R0,R0,R0])
    (ok : α → Prop) [DecidablePred ok] (o : Coord [])
    (h : ∀ j ∈ js, ((f j).eval env).get .here o = if ok j then 1 else 0) :
    ((allFactors f js).eval env).get .here o = if ∀ j ∈ js, ok j then 1 else 0 := by
  induction js with
  | nil => simp [allFactors]; rfl
  | cons j js ih =>
    rw [allFactors, productMask_eval, h j (by simp), ih (fun a ha => h a (by simp [ha]))]
    simp only [List.forall_mem_cons]
    by_cases hj : ok j <;> simp [hj]

private theorem sphereFactor_eval (w : Tensor (Vec n)) (r z L : ℝ) (j : ℕ) (o : Coord []) :
    ((sphereFactor j).eval (knotInputs w r z L)).get .here o =
      if r ≠ L * vectorEntry w j / (1-vectorEntry w j) then 1 else 0 := by
  classical
  let b : Tensor R0 := (readAt (.here : Slot [Vec n,R0,R0,R0] _) j).eval (knotInputs w r z L)
  have hb (i : Coord []) : b i = vectorEntry w j := by
    simpa only [b,knotInputs,Tuple.get,packedEntry,vectorEntry,Nat.zero_add] using
      readAt_eval (.here : Slot [Vec n,R0,R0,R0] _) j (knotInputs w r z L) i
  change (∑ _ : Coord [], ∑ _ : Coord [], ∑ i : Coord [],
    (r-L*b i/(1-b i))/(r-L*b i/(1-b i))) = _
  simp only [hb]
  by_cases h : r = L*vectorEntry w j/(1-vectorEntry w j) <;> simp [Coord,h,sub_ne_zero]

private theorem coneFactor_eval (w : Tensor (Vec n)) (r z L : ℝ) (j : ℕ) (o : Coord []) :
    ((coneFactor j).eval (knotInputs w r z L)).get .here o =
      if z ≠ vectorEntry w j * r ∧ -z ≠ vectorEntry w j * r then 1 else 0 := by
  classical
  let b : Tensor R0 := (readAt (.here : Slot [Vec n,R0,R0,R0] _) j).eval (knotInputs w r z L)
  have hb (i : Coord []) : b i = vectorEntry w j := by
    simpa only [b,knotInputs,Tuple.get,packedEntry,vectorEntry,Nat.zero_add] using
      readAt_eval (.here : Slot [Vec n,R0,R0,R0] _) j (knotInputs w r z L) i
  change (∑ _ : Coord [], ∑ _ : Coord [], ∑ i : Coord [],
    ((z-b i*r)/(z-b i*r))*((-z-b i*r)/(-z-b i*r))) = _
  simp only [hb]
  by_cases h₁ : z = vectorEntry w j*r <;> by_cases h₂ : -z = vectorEntry w j*r <;>
    simp [Coord, h₁, h₂, div_self, sub_ne_zero]

private theorem mul_indicators (A B : Prop) [Decidable A] [Decidable B] :
    (if A then (1 : ℝ) else 0) * (if B then 1 else 0) = if A ∧ B then 1 else 0 := by
  by_cases ha : A <;> by_cases hb : B <;> simp [ha,hb]

private theorem outside_ofFn (f : Fin n → ℝ) (Q : ℝ → Prop) :
    (¬ ∃ b ∈ List.ofFn f, Q b) ↔ ∀ i, ¬ Q (f i) := by
  simp only [List.mem_ofFn]
  constructor
  · intro h i hi
    exact h ⟨f i, ⟨i,rfl⟩, hi⟩
  · rintro h ⟨b, ⟨i,rfl⟩, hi⟩
    exact h i hi

private theorem splineFactors_eval (t x : JetSpline.Axis) (w : Tensor (JetSpline.Data t x))
    (P : ShapeParams) (y : Space) (o : Coord []) :
    ((splineFactors t x).eval (knotInputs w ‖y‖ (y 2) P.chartLength)).get .here o =
      if OutsideSpline P (KnotZero.planeOf y) (JetSpline.decode t x w).toSpline then 1 else 0 := by
  classical
  let inp := knotInputs w ‖y‖ (y 2) P.chartLength
  have s : ((allFactors (fun i : Fin (t.cells+1) => sphereFactor i.val) (List.finRange _)).eval inp).get .here o =
      if ∀ i : Fin (t.cells+1), ‖y‖ ≠ chartRadius P (vectorEntry w i.val) then 1 else 0 := by
    rw [allFactors_eval _ _ inp (fun i : Fin (t.cells+1) => ‖y‖ ≠ chartRadius P (vectorEntry w i.val))
      _ (fun j _ => sphereFactor_eval w ‖y‖ (y 2) P.chartLength j.val o)]
    simp only [List.mem_finRange, true_implies]
  have a : ((allFactors (fun i : Fin (x.cells+1) => coneFactor (t.cells+1+i.val))
      (List.finRange _)).eval inp).get .here o =
      if ∀ i : Fin (x.cells+1), y 2 ≠ vectorEntry w (t.cells+1+i.val) * ‖y‖ ∧
        -(y 2) ≠ vectorEntry w (t.cells+1+i.val) * ‖y‖ then 1 else 0 := by
    rw [allFactors_eval _ _ inp (fun i : Fin (x.cells+1) => y 2 ≠ vectorEntry w (t.cells+1+i.val) * ‖y‖ ∧
      -(y 2) ≠ vectorEntry w (t.cells+1+i.val) * ‖y‖)
      _ (fun j _ => coneFactor_eval w ‖y‖ (y 2) P.chartLength (t.cells+1+j.val) o)]
    simp only [List.mem_finRange, true_implies]
  change ((splineFactors t x).eval inp).get .here o = _
  erw [splineFactors, productMask_eval, s, a, mul_indicators]
  refine if_congr ?_ rfl rfl
  let p := KnotZero.planeOf y
  have plane : planeNorm p = ‖y‖ := VelocityChart.planeNorm_planeOf y
  have mirrorPlane : planeNorm (reflPlane p) = ‖y‖ := VelocityChart.planeNorm_mirror y
  have z : p.2 = y 2 := rfl
  change _ ↔ OutsideSpline P p _
  simp only [OutsideSpline, splineKnots, sphereKnots, coneKnots, Set.mem_union, Set.mem_ofPred_eq,
    JetSpline.decode, JetSpline.Axis.decode, GivenShape.JetSpline.toSpline, zero_add,
    not_or, outside_ofFn, plane, mirrorPlane, z, forall_and]
  tauto


private theorem splineMask_eval (t x : JetSpline.Axis) (w : Tensor (Vec n))
    (P : ShapeParams) (y : Space) (offset : ℕ) (o : Coord []) :
    ((splineMask t x offset).eval (knotInputs w ‖y‖ (y 2) P.chartLength)).get .here o =
      if OutsideSpline P (KnotZero.planeOf y) (jetAt w offset t x).toSpline then 1 else 0 := by
  erw [splineMask, TensorMap.pipeMaps_eval]
  exact splineFactors_eval t x _ P y o

private theorem outside_unused (P : ShapeParams) (p : ℝ × ℝ) :
    OutsideSpline P p unusedJet.toSpline := by
  simp [OutsideSpline, splineKnots, sphereKnots, coneKnots, unusedJet, GivenShape.JetSpline.toSpline]

private theorem memberMask_eval (c : Chart) (rep : Member) (w : Tensor (rep.localData c))
    (P : ShapeParams) (y : Space) (o : Coord []) :
    ((memberMask c rep).eval (knotInputs w ‖y‖ (y 2) P.chartLength)).get .here o =
      if OutsideKey P (KnotZero.planeOf y) (rep.paperJets c w).toAmp then 1 else 0 := by
  classical
  cases rep <;>
    rw [memberMask, gridMask, productMask_eval, splineMask_eval, splineMask_eval, mul_indicators] <;>
    apply if_congr _ rfl rfl <;>
    simp [OutsideKey, Member.paperJets, JetKeyData.toAmp, outside_unused]

private theorem memberAt_eval (c : Chart) (pre post : List Member) (rep : Member)
    (w : (certificate c (pre++rep::post)).witness) (P : ShapeParams) (y : Space) (o : Coord []) :
    ((memberAt c (common c + (pre.map Member.width).sum) rep).eval
      (knotInputs w.val ‖y‖ (y 2) P.chartLength)).get .here o =
      if OutsideKey P (KnotZero.planeOf y) ((givenJets c (pre++rep::post) w.val).data rep.paperKey).toAmp
      then 1 else 0 := by
  rw [memberAt, TensorMap.pipeMaps_eval, givenJets_at]
  exact memberMask_eval c rep (memberData c pre rep post w.val) P y o

private theorem memberFactors_eval (c : Chart) (rs pre tail : List Member)
    (w : (certificate c rs).witness) (P : ShapeParams) (y : Space) (o : Coord [])
    (h : pre++tail = rs) :
    ((memberFactors c (common c + (pre.map Member.width).sum) tail).eval
      (knotInputs w.val ‖y‖ (y 2) P.chartLength)).get .here o =
      if ∀ rep ∈ tail, OutsideKey P (KnotZero.planeOf y) ((givenJets c rs w.val).data rep.paperKey).toAmp
      then 1 else 0 := by
  classical
  induction tail generalizing pre with
  | nil => simp [memberFactors, allFactors]; rfl
  | cons rep tail ih =>
    have e : (pre++[rep])++tail = rs := by simpa using h
    have off : common c + ((pre++[rep]).map Member.width).sum =
        common c + (pre.map Member.width).sum + rep.width := by
      simp [List.map_append, Nat.add_assoc]
    have front := memberAt_eval c pre tail rep
    rw [memberFactors, productMask_eval, ← off, ih (pre++[rep]) e]
    have head :
        ((memberAt c (common c + (pre.map Member.width).sum) rep).eval
          (knotInputs w.val ‖y‖ (y 2) P.chartLength)).get .here o =
        if OutsideKey P (KnotZero.planeOf y) ((givenJets c rs w.val).data rep.paperKey).toAmp
        then 1 else 0 := by
      subst rs
      exact front w P y o
    rw [head, mul_indicators]
    simp only [List.forall_mem_cons]


private theorem chartLength_entry (c : Chart) (rs : List Member) (w : Tensor (Data c rs)) :
    (shapeParams c rs w).chartLength = vectorEntry w 0 := by
  let sw := stepData c rs w
  let stepN := (StepPhase.Data c.stepCells c.stepDegree).shape.head!
  have hs : 0 < stepN := by change 0 < 1+_+_; omega
  have hw : 0 < (Data c rs).shape.head! := by
    change 0 < ((stepN+2+c.parameters)+(c.originDegree+2))+_; omega
  have read : (shapeParams c rs w).chartLength = vectorEntry sw 0 := sum_delta_vector sw 0
  rw [read]
  have entry {n : ℕ} (v : Tensor (Vec n)) (i : Fin n) : vectorEntry v i.val = v (vecCoord i) :=
    dite_eq_left i.isLt
  exact (entry sw ⟨0,hs⟩).trans
    ((stepData_entry c rs w ⟨0,hs⟩ ⟨0,hw⟩ rfl).trans (entry w ⟨0,hw⟩).symm)

private theorem origin_edge_entry (c : Chart) (rs : List Member) (w : Tensor (Data c rs)) :
    (shapeParams c rs w).origin.edge = vectorEntry w (header c) := by
  unfold shapeParams
  cases c.wholeOrigin <;> simp [originShape, originEdge, packedEntry, vectorEntry]

private theorem geometry_eval (c : Chart) (rs : List Member) (w : Tensor (Data c rs))
    (y : Space) :
    (knotGeometry c rs).eval (.cons w (.cons (vectorTensor y) .nil)) =
      (knotInputs w ‖y‖ (y 2) (shapeParams c rs w).chartLength).append
        (.cons (scalar (if (KnotZero.planeOf y).1 ≠ 0 ∧ y 2 ≠ 0 then 1 else 0)) .nil) := by
  classical
  let env : Tuple Tensor [Data c rs,Vec 3] := .cons w (.cons (vectorTensor y) .nil)
  let L := (readAt (.here : Slot [Data c rs,Vec 3] _) 0).eval env
  let sq := (normSq (.next .here : Slot [Data c rs,Vec 3] _)).eval env
  let j (i : ℕ) := (readAt (.next .here : Slot [Data c rs,Vec 3] _) i).eval env
  let r : Tensor R0 := fun _ => ∑ o : Coord [], Real.sqrt (sq o)
  let ae : Tensor R0 := fun _ => ∑ a : Coord [], ∑ b : Coord [], ∑ d : Coord [],
      ((j 0 a)^2+(j 1 b)^2)/((j 0 a)^2+(j 1 b)^2)*(j 2 d/j 2 d)
  change Tuple.cons w (.cons r (.cons (j 2) (.cons L (.cons ae .nil)))) = _
  have lj (o : Coord []) : L o = (shapeParams c rs w).chartLength := by
    rw [chartLength_entry]
    simpa only [L,env,Tuple.get,packedEntry,vectorEntry,Nat.zero_add] using
      readAt_eval (.here : Slot [Data c rs,Vec 3] _) 0 env o
  have sj (o : Coord []) : sq o = ‖y‖^2 := normSq_eval _ _ _ (fun _ => rfl) _
  have rj (o : Coord []) : r o = ‖y‖ := by
    simp [r,sj,Coord,Real.sqrt_sq (norm_nonneg y)]
  have jj (i : Fin 3) (o : Coord []) : j i.val o = y i := by
    refine (readAt_eval (.next .here : Slot [Data c rs,Vec 3] _) i.val env o).trans ?_
    change packedEntry (vectorTensor y) 0 i.val = y i
    simp only [packedEntry, Nat.zero_add, i.isLt, dite_true]
    rfl
  have aej (o : Coord []) : ae o =
      if (KnotZero.planeOf y).1 ≠ 0 ∧ y 2 ≠ 0 then 1 else 0 := by
    have rad : Real.sqrt (y 0^2+y 1^2) ≠ 0 ↔ y 0^2+y 1^2 ≠ 0 := by
      rw [Real.sqrt_ne_zero']
      constructor
      · exact ne_of_gt
      · intro h
        exact lt_of_le_of_ne (by positivity) h.symm
    have x (o : Coord []) : j 0 o = y 0 := jj 0 o
    have u (o : Coord []) : j 1 o = y 1 := jj 1 o
    have z (o : Coord []) : j 2 o = y 2 := jj 2 o
    simp only [ae, x, u, z, KnotZero.planeOf, rad]
    by_cases h : y 0^2+y 1^2 = 0 <;> by_cases h' : y 2 = 0 <;> simp [Coord, h, h']
  have jz (o : Coord []) : j 2 o = y 2 := jj 2 o
  rw [funext lj, funext rj, funext jz, funext aej]
  rfl

private theorem outside_mirror_iff (P : ShapeParams) (D : TimeFieldData) (y : Space) :
    KnotZero.planeOf y ∉ mirrorKnots P D ↔
      (‖y‖ ≠ chartRadius P P.origin.edge ∧ ∀ k ∈ D.keys, OutsideKey P (KnotZero.planeOf y) (D.amp k)) ∧
      ((KnotZero.planeOf y).1 ≠ 0 ∧ y 2 ≠ 0) := by
  let p := KnotZero.planeOf y
  have e₁ : p.1 ≠ 0 → p ≠ 0 := fun ne eq => ne (congrArg Prod.fst eq)
  have e₂ : p.1 ≠ 0 → reflPlane p ≠ 0 := fun ne eq => ne (congrArg Prod.fst eq)
  change (¬ (p ∈ shapeKnots P D ∨ reflPlane p ∈ shapeKnots P D)) ↔ _
  simp only [shapeKnots, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_iUnion,
    exists_prop, sphereKnots, List.mem_singleton, exists_eq_left,
    show p.2 = y 2 from rfl, neg_eq_zero,
    show planeNorm p = ‖y‖ from VelocityChart.planeNorm_planeOf y,
    show planeNorm (reflPlane p) = ‖y‖ from VelocityChart.planeNorm_mirror y,
    outsideKey_iff, not_or, not_exists, not_and]
  constructor
  · rintro ⟨⟨⟨⟨⟨hz,ha⟩,_⟩,hr⟩,h⟩,_,hh⟩
    exact ⟨⟨hr,fun k hk => ⟨h k hk,hh k hk⟩⟩,ha,hz⟩
  · rintro ⟨⟨hr,h⟩,ha,hz⟩
    exact ⟨⟨⟨⟨⟨hz,ha⟩,e₁ ha⟩,hr⟩,fun k hk => (h k hk).1⟩,
      ⟨⟨⟨⟨hz,ha⟩,e₂ ha⟩,hr⟩,fun k hk => (h k hk).2⟩⟩

/-- Off the mirror knots the selected paper spline pieces are interior to their cells. -/
theorem fieldInterior_of_outside_mirror (P : ShapeParams) (D : TimeFieldData) (y : Space)
    (hL : 0 < P.chartLength) (h : KnotZero.planeOf y ∉ mirrorKnots P D) :
    VelocityChart.FieldInterior P D y := by
  obtain ⟨⟨edge, keys⟩, axis, _⟩ := (outside_mirror_iff P D y).mp h
  have offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0 := by
    by_contra! hz
    exact axis (by simp [KnotZero.planeOf, hz.1, hz.2])
  have nonzero : y ≠ 0 := by
    rintro rfl
    simp at offAxis
  have radius := chartRadius_at_point P hL y
  have spline (S : Spline) (hS : OutsideSpline P (KnotZero.planeOf y) S) :
      VelocityChart.SplineInterior P S y := by
    constructor
    · intro ht
      apply hS.1
      exact Or.inl ⟨chartCoord P y, ht, (VelocityChart.planeNorm_planeOf y).trans radius.symm⟩
    · intro hx
      apply hS.1
      refine Or.inr ⟨heightRatio y, hx, ?_⟩
      rw [VelocityChart.planeNorm_planeOf]
      change y 2 = (y 2 / ‖y‖) * ‖y‖
      exact (div_mul_cancel₀ _ (norm_ne_zero_iff.mpr nonzero)).symm
  refine ⟨offAxis, fun e => edge (e ▸ radius.symm), ?_⟩
  intro k hk
  obtain ⟨hr, hp, hs, hw⟩ := keys k hk
  exact ⟨spline _ hr, spline _ hp, spline _ hs, spline _ hw⟩

/-- Reflection of a physical point preserves membership in the mirror-knot set. -/
theorem flipPoint_mem_mirrorKnots (P : ShapeParams) (D : TimeFieldData) (y : Space) :
    KnotZero.planeOf (flipPoint y) ∈ mirrorKnots P D ↔ KnotZero.planeOf y ∈ mirrorKnots P D := by
  have e : KnotZero.planeOf (flipPoint y) = reflPlane (KnotZero.planeOf y) := by
    unfold KnotZero.planeOf
    simp [flipPoint_apply, frameSign]
  rw [e]
  simpa only [mirrorKnots, Set.mem_ofPred_eq, neg_neg] using
    (@or_comm (reflPlane (KnotZero.planeOf y) ∈ shapeKnots P D)
      (KnotZero.planeOf y ∈ shapeKnots P D))

theorem outsideMirror_flip {P : ShapeParams} {D : TimeFieldData} {y : Space}
    (h : KnotZero.planeOf y ∉ mirrorKnots P D) :
    KnotZero.planeOf (flipPoint y) ∉ mirrorKnots P D :=
  fun hf => h ((flipPoint_mem_mirrorKnots P D y).mp hf)

/-- The packed mask uses exactly the paper's mirrored knot values at every point. -/
theorem knotMask_eval (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (y : Space) (o : Coord []) :
    ((knotMask c rs).eval (.cons w.val (.cons (vectorTensor y) .nil))).get .here o =
      if KnotZero.planeOf y ∈ mirrorKnots (shapeParams c rs w.val) (givenJets c rs w.val).model
      then 0 else 1 := by
  classical
  let P := shapeParams c rs w.val
  let J := givenJets c rs w.val
  erw [knotMask, TensorMap.pipeMaps_eval, geometry_eval, productMask_eval, TensorMap.pipeMaps_eval]
  change ((productMask (sphereFactor (header c)) (memberFactors c (common c) rs)).eval
    (knotInputs w.val ‖y‖ (y 2) P.chartLength)).get .here o *
    (if (KnotZero.planeOf y).1 ≠ 0 ∧ y 2 ≠ 0 then 1 else 0) = _
  rw [productMask_eval, sphereFactor_eval, ← origin_edge_entry c rs w.val]
  have hm := memberFactors_eval c rs [] rs w P y o rfl
  simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hm
  rw [hm, mul_indicators, mul_indicators]
  have keys :
      (∀ r ∈ rs, OutsideKey P (KnotZero.planeOf y) ((J.data r.paperKey).toAmp)) ↔
        ∀ k ∈ J.model.keys, OutsideKey P (KnotZero.planeOf y) (J.model.amp k) := by
    rw [outside_model_keys]
    simp [J, givenJets_keys, List.mem_map]
  change (if (‖y‖ ≠ chartRadius P P.origin.edge ∧
      (∀ r ∈ rs, OutsideKey P (KnotZero.planeOf y) (J.data r.paperKey).toAmp)) ∧
      ((KnotZero.planeOf y).1 ≠ 0 ∧ y 2 ≠ 0) then (1 : ℝ) else 0) =
    if KnotZero.planeOf y ∈ mirrorKnots P J.model then 0 else 1
  have cond : ((‖y‖ ≠ chartRadius P P.origin.edge ∧
      (∀ r ∈ rs, OutsideKey P (KnotZero.planeOf y) (J.data r.paperKey).toAmp)) ∧
      ((KnotZero.planeOf y).1 ≠ 0 ∧ y 2 ≠ 0)) ↔
      KnotZero.planeOf y ∉ mirrorKnots P J.model := by
    rw [keys, outside_mirror_iff]
  rw [if_congr cond rfl rfl]
  split_ifs <;> simp_all

/-- A phase shift leaves every condition in the packed mask unchanged. -/
theorem knotMask_moved_eval (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (q : Tensor (Vec c.parameters)) (y : Space) (o : Coord []) :
    ((knotMask c rs).eval (.cons w.val (.cons (vectorTensor y) .nil))).get .here o =
      if KnotZero.planeOf y ∈ mirrorKnots (movedShapeParams c rs w.val q) (givenJets c rs w.val).model
      then 0 else 1 := knotMask_eval c rs w y o

/-- The same scalar mask multiplies every harmonic of the installed Hessian. -/
theorem knotMask_modeSecondDeriv (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (ξ : FourierReference.Harmonic) (σ : ℝ) (y : Space) (o : Coord [])
    (ijl : Fin 3 × Fin 3 × Fin 3) :
    let P := shapeParams c rs w.val
    let D := (givenJets c rs w.val).model
    modeSecondDeriv ξ (knotZeroHess P D) σ y ijl =
      (((knotMask c rs).eval (.cons w.val (.cons (vectorTensor y) .nil))).get .here o : ℂ) *
        modeSecondDeriv ξ (shapeHess P D) σ y ijl := by
  classical
  intro P D
  rw [knotZeroHess, FourierReference.modeSecondDeriv_zeroOn, knotMask_eval]
  by_cases h : KnotZero.planeOf y ∈ mirrorKnots P D <;> simp [h, P, D] at *

end
end AlpogeBuckmaster.Translation.ProfileField
