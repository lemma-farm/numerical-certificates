import Auxiliary.PotentialCylCoefficients

namespace AlpogeBuckmaster.Translation.PotentialCyl

open NumericalCertificates RealNode Breakdown.CertCell.GivenShape Breakdown.PotentialShape
open JetSpline (Axis)
open private parent slack radiusArgs radiusChecks splineArgs componentCheck checks splineChecks
  from Certificate.PotentialCyl
noncomputable section

private abbrev read (f : TensorMap [P] [Q]) (w : Tensor P) : Tensor Q :=
  (f.eval (.cons w .nil)).get .here

def meshValue (s : Layout P) (w : Tensor P) : ℝ := read s.meshRadius w scalarCoord
def supportValue (s : Layout P) (w : Tensor P) : ℝ := read s.support w scalarCoord

def decode (s : Layout P) (w : Tensor P) : CylModeData where
  labels := s.labels.toFinset
  amp l i :=
    let r := s.amp l i
    JetSpline.decode r.t r.x (read r.data w)

private theorem single (xs : Tuple Tensor [Q]) : xs = .cons (xs.get .here) .nil := by
  cases xs with | cons a tail => cases tail; rfl

private theorem scalar_read (f : TensorMap [P] [R0]) (w : Tensor P) :
    f.eval (.cons w .nil) = .cons (scalar (read f w scalarCoord)) .nil := by
  rw [single (f.eval _)]
  congr 1
  funext u
  exact congrArg (read f w) (funext fun j => Fin.elim0 j)

private theorem radiusArgs_eval (s : Layout P) (w : Tensor P) (ε : ℝ) :
    (radiusArgs s).eval (.cons w (.cons (scalar ε) .nil)) =
      .cons (scalar (meshValue s w)) (.cons (scalar (supportValue s w)) .nil) := by
  simp only [radiusArgs, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  change ((s.meshRadius.eval (.cons w .nil)).append (s.support.eval (.cons w .nil))) = _
  simp only [scalar_read, Tuple.append, meshValue, supportValue]

private theorem splineArgs_eval (s : Layout P) (r : SplineLayout P) (w : Tensor P) (ε : ℝ) :
    (splineArgs s r).eval (.cons w (.cons (scalar ε) .nil)) =
      .cons (read r.data w) (splineTests ε (meshValue s w) (supportValue s w)) := by
  simp only [splineArgs, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, radiusArgs_eval]
  change (r.data.eval (.cons w .nil)).append
    ((.cons (a := R0) (scalar ε) .nil : Tuple Tensor [R0]).append
      (.cons (scalar (meshValue s w)) (.cons (scalar (supportValue s w)) .nil))) = _
  rw [single (r.data.eval _)]
  rfl

attribute [local irreducible] Region.Mem splineChecks certificate

private theorem fold_checks (rs : List (Region P T)) (last : Region P T)
    (w : Tensor P) (xs : Tuple Tensor T) (ok : (rs.foldr Region.inter last).Mem w xs) :
    last.Mem w xs ∧ ∀ r ∈ rs, r.Mem w xs := by
  induction rs with
  | nil => exact ⟨ok, by simp⟩
  | cons first tail ih =>
    obtain ⟨head, rest⟩ := (Region.inter_mem _ _ _ _).1 ok
    obtain ⟨endOk, each⟩ := ih rest
    exact ⟨endOk, fun r h => (List.mem_cons.mp h).elim (fun e => e ▸ head) (each r)⟩

private theorem certificate_checks (s : Layout P) (w : (certificate s).witness)
    (ε : ℝ) (hε : 0 < ε) :
    let test := Tuple.cons (F := Tensor) (a := R0) (scalar ε) .nil
    (radiusChecks s).Mem w.val test ∧ ∀ l ∈ s.labels, ∀ a, (componentCheck s l a).Mem w.val test := by
  intro test
  have premise : (certificate s).premise.Mem w.val test := by
    unfold certificate Region.Mem
    exact ⟨fun _ => hε, trivial⟩
  have pass := w.property test premise
  unfold certificate at pass
  obtain ⟨radius, each⟩ := fold_checks (checks s) (radiusChecks s) w.val test pass
  refine ⟨radius, fun l hl a => each _ ?_⟩
  exact List.mem_flatMap.mpr ⟨l, hl, List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩⟩

private theorem radius_facts (s : Layout P) (w : (certificate s).witness) :
    0 < supportValue s w.val ∧ supportValue s w.val < meshValue s w.val := by
  have c := (certificate_checks s w 1 zero_lt_one).1
  unfold radiusChecks Region.Mem at c
  rw [TensorMap.pipeMaps_eval, radiusArgs_eval] at c
  refine ⟨c.1 scalarCoord, sub_pos.mp ?_⟩
  have d := c.2.1 scalarCoord
  change (0 : ℝ) < ∑ _ : Coord [], ∑ _ : Coord [],
    (meshValue s w.val - supportValue s w.val) at d
  simpa [Coord] using d

private theorem component_facts (s : Layout P) (w : (certificate s).witness)
    (l : ℤ × ℤ) (hl : l ∈ s.labels) (a : Fin 3) (ε : ℝ) (hε : 0 < ε) :
    let r := s.amp l a
    (splineChecks r).Mem (read r.data w.val) (splineTests ε (meshValue s w.val) (supportValue s w.val)) := by
  intro r
  have c := (certificate_checks s w ε hε).2 l hl a
  unfold componentCheck Region.Mem at c
  rw [TensorMap.pipeMaps_eval, splineArgs_eval] at c
  unfold Region.Mem
  exact c

private theorem knot_at (a : Axis) (v : Tensor (Vec n)) (offset : ℕ) (i : Fin (a.cells+1)) (fallback : ℝ) :
    (a.decode v offset).breaks.getD i.val fallback = vectorEntry v (offset+i.val) := by
  change (List.ofFn _).getD _ _ = _
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt), List.getElem_ofFn]

private theorem support_knots (r : SplineLayout P) (v : Tensor (JetSpline.Data r.t r.x)) (M R : ℝ)
    (g : Geometry r v M R) :
    let H := JetSpline.decode r.t r.x v
    R ∈ H.tAxis.breaks ∧ R ∈ H.xAxis.breaks ∧ -R ∈ H.xAxis.breaks := by
  intro H
  exact ⟨List.mem_ofFn.mpr ⟨r.tCut, by simpa only [Nat.zero_add] using g.radialCut⟩,
    List.mem_ofFn.mpr ⟨r.xHi, g.upperCut⟩, List.mem_ofFn.mpr ⟨r.xLo, g.lowerCut⟩⟩

private theorem radial_index (r : SplineLayout P) (v : Tensor (JetSpline.Data r.t r.x)) (M R : ℝ)
    (g : Geometry r v M R) (i : Fin (r.t.cells+1))
    (hi : R ≤ |(JetSpline.decode r.t r.x v).tAxis.breaks.getD i.val R|) : r.tCut.val ≤ i.val := by
  let f (i : Fin (r.t.cells+1)) := vectorEntry v (0+i.val)
  have mono : StrictMono f := List.pairwise_ofFn.mp g.tAxis.sorted
  have hhead := g.tAxis.first
  change (List.ofFn f).head? = some 0 at hhead
  have first : f 0 = 0 := by simpa only [List.ofFn_succ, List.head?_cons, Option.some.injEq] using hhead
  have zero : 0 ≤ f i := first ▸ mono.monotone (Fin.zero_le i)
  change R ≤ |(r.t.decode v 0).breaks.getD i.val R| at hi
  rw [knot_at r.t v 0 i R, show vectorEntry v (0+i.val) = f i by rfl, abs_of_nonneg zero] at hi
  by_contra! before
  have h := mono (show i < r.tCut from before)
  have cut : f r.tCut = R := by simpa only [f, Nat.zero_add] using g.radialCut
  exact (not_lt_of_ge hi) (cut ▸ h)

private theorem height_index (r : SplineLayout P) (v : Tensor (JetSpline.Data r.t r.x)) (M R : ℝ)
    (g : Geometry r v M R) (i : Fin (r.x.cells+1))
    (hi : R ≤ |(JetSpline.decode r.t r.x v).xAxis.breaks.getD i.val R|) :
    i.val ≤ r.xLo.val ∨ r.xHi.val ≤ i.val := by
  let f (i : Fin (r.x.cells+1)) := vectorEntry v (r.t.cells+1+i.val)
  have mono : StrictMono f := List.pairwise_ofFn.mp g.xAxis.sorted
  change R ≤ |(r.x.decode v (r.t.cells+1)).breaks.getD i.val R| at hi
  rw [knot_at r.x v (r.t.cells+1) i R] at hi
  by_contra! inside
  have hlow := mono (show r.xLo < i from inside.1)
  have hhigh := mono (show i < r.xHi from inside.2)
  exact (not_lt_of_ge hi) (abs_lt.mpr ⟨g.lowerCut ▸ hlow, g.upperCut ▸ hhigh⟩)

private theorem spline_vanishes (r : SplineLayout P) (v : Tensor (JetSpline.Data r.t r.x))
    (M R : ℝ) (g : Geometry r v M R)
    (pass : ∀ ε : ℝ, 0 < ε → (splineChecks r).Mem v (splineTests ε M R)) :
    VanishesBeyond (JetSpline.decode r.t r.x v) R := by
  unfold VanishesBeyond
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k p e hk
    by_cases bound : k ≤ r.t.cells
    · exact coefficient_zero r v M R pass _ _
        (Or.inl (radial_index r v M R g ⟨k, Nat.lt_succ_of_le bound⟩ hk))
    · exact JetSpline.decode_unsupported (t := r.t) (x := r.x) v _ _ (Or.inl (by simp [Axis.index, bound]))
  · intro i s e h₁ _
    by_cases bound : i < r.t.cells
    · exact coefficient_zero r v M R pass _ _
        (Or.inl (radial_index r v M R g (Fin.castSucc ⟨i, bound⟩) h₁))
    · exact JetSpline.decode_unsupported (t := r.t) (x := r.x) v _ _ (Or.inl (by simp [Axis.index, bound]))
  · intro d k p hk
    by_cases bound : k ≤ r.x.cells
    · exact coefficient_zero r v M R pass _ _
        (Or.inr (height_index r v M R g ⟨k, Nat.lt_succ_of_le bound⟩ hk))
    · exact JetSpline.decode_unsupported (t := r.t) (x := r.x) v _ _ (Or.inr (by simp [Axis.index, bound]))
  · intro d i s h₁ h₂
    by_cases bound : i < r.x.cells
    · let cell : Fin r.x.cells := ⟨i, bound⟩
      exact coefficient_zero r v M R pass _ _ (Or.inr
        ⟨height_index r v M R g cell.castSucc h₁, height_index r v M R g cell.succ h₂⟩)
    · exact JetSpline.decode_unsupported (t := r.t) (x := r.x) v _ _ (Or.inr (by simp [Axis.index, bound]))

/-- The finite cylindrical pin field satisfies the paper's complete mesh and
support predicate on the radii and coefficient tables read by its decoder. -/
theorem decoded_valid (s : Layout P) (w : (certificate s).witness) :
    IsCylModeData (meshValue s w.val) (supportValue s w.val) (decode s w.val) := by
  let M := meshValue s w.val
  let R := supportValue s w.val
  have checked (l : ℤ × ℤ) (hl : l ∈ (decode s w.val).labels) (a : Fin 3) (ε : ℝ) (hε : 0 < ε) :=
    component_facts s w l (List.mem_toFinset.mp hl) a ε hε
  have geometry (l : ℤ × ℤ) (hl : l ∈ (decode s w.val).labels) (a : Fin 3) :=
    spline_geometry (s.amp l a) (read (s.amp l a).data w.val) M R (checked l hl a)
  exact ⟨radius_facts s w, fun l hl a => ⟨(geometry l hl a).tAxis, (geometry l hl a).xAxis⟩,
    fun l hl a => support_knots _ _ M R (geometry l hl a),
    fun l hl a => spline_vanishes _ _ M R (geometry l hl a) (checked l hl a)⟩

end
end AlpogeBuckmaster.Translation.PotentialCyl
