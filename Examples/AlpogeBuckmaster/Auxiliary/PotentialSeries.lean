import Certificate.PotentialSeries
import Translation.JetMesh

namespace AlpogeBuckmaster.Translation.PotentialSeries
open NumericalCertificates RealNode JetSpline
noncomputable section

def ScalarLayout.values (s : ScalarLayout P) (w : Tensor P) : Tensor (JetSpline.Data s.t s.x) :=
  (s.jet.eval (.cons w .nil)).get .here

def KeyLayout.scalar (s : KeyLayout P) : Kind → Component → ScalarLayout P
  | .theta => s.theta
  | .phi => s.phi
  | .radialFlux => s.radialFlux
  | .polarFlux => s.polarFlux
  | .pressure => fun _ => s.pressure

private def test (ε : ℝ) : Tuple Tensor [R0] :=
  .cons (fun _ => ε) .nil

private def origin : Coord [] := fun i => Fin.elim0 i

attribute [local irreducible] Region.Mem

private theorem onScalar_mem (s : ScalarLayout P) (r : Region (JetSpline.Data s.t s.x) [R0])
    (w : Tensor P) (ε : ℝ) :
    (onScalar s r).Mem w (test ε) ↔ r.Mem (s.values w) (test ε) := by
  unfold onScalar Region.Mem
  rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  have args : (s.jet.eval (.cons w .nil)).append (test ε) = .cons (s.values w) (test ε) := by
    unfold ScalarLayout.values
    cases s.jet.eval (.cons w .nil) with | cons _ tail =>
    cases tail
    rfl
  exact congrArg (fun xs => allPositive r.shapes (r.residuals.eval xs)) args |>.to_iff

private theorem fold_mem (rs : List (Region P [R0])) (tail : Region P [R0])
    (w : Tensor P) (xs : Tuple Tensor [R0]) (h : (rs.foldr Region.inter tail).Mem w xs) :
    ∀ r ∈ rs, r.Mem w xs := by
  induction rs with
  | nil => simp
  | cons head rs ih =>
    obtain ⟨hh, ht⟩ := (Region.inter_mem _ _ _ _).1 h
    intro r hr
    rcases List.mem_cons.mp hr with he | he
    · exact he ▸ hh
    · exact ih ht r he

private theorem mem_checks (s : Layout P) (κ : Key) (hκ : κ ∈ s.keys) (k : Kind) (c : Component)
    (r : Region (JetSpline.Data ((s.data κ).scalar k c).t ((s.data κ).scalar k c).x) [R0])
    (hr : r ∈ scalarChecks ((s.data κ).scalar k c) k κ.nonAxis) :
    onScalar ((s.data κ).scalar k c) r ∈ checks s := by
  unfold checks
  apply List.mem_flatMap.mpr
  refine ⟨κ, hκ, ?_⟩
  have hc : c ∈ [Component.plus, .minus, .axial] := by cases c <;> simp
  cases k
  · apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨c, hc, ?_⟩
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl ⟨r, hr, rfl⟩))
  · apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨c, hc, ?_⟩
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨r, hr, rfl⟩))
  · apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨c, hc, ?_⟩
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨r, hr, rfl⟩)
  · apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨c, hc, ?_⟩
    simp only [List.mem_append, List.mem_map]
    exact Or.inr ⟨r, hr, rfl⟩
  · apply List.mem_append_right
    exact List.mem_map.mpr ⟨r, hr, rfl⟩

/-- The local spline constraints for a selected key and component hold on its exact tensor view. -/
def ScalarPass (s : ScalarLayout P) (w : Tensor P) (k : Kind) (nonAxis : Bool) : Prop :=
  ∀ r ∈ scalarChecks s k nonAxis, ∀ ε : ℝ, 0 < ε → r.Mem (s.values w) (test ε)

theorem scalar_pass (s : Layout P) (w : (certificate s).witness)
    (κ : Key) (hκ : κ ∈ s.keys) (k : Kind) (c : Component) :
    ScalarPass ((s.data κ).scalar k c) w.val k κ.nonAxis := by
  intro r hr ε hε
  have premise : (certificate s).premise.Mem w.val (test ε) := by
    unfold Region.Mem
    exact ⟨fun _ => hε, trivial⟩
  have pass := fold_mem _ _ w.val (test ε) (w.property _ premise) _
    (mem_checks s κ hκ k c r hr)
  exact (onScalar_mem _ r w.val ε).mp pass

def meshWitness {s : ScalarLayout P} {w : Tensor P} {k : Kind} {b : Bool}
    (h : ScalarPass s w k b) : (mesh s.t s.x).witness :=
  ⟨s.values w, by
    intro xs hxs
    cases xs with | cons ε tail =>
    cases tail
    let ε₀ := ε origin
    have eq : ε = fun _ => ε₀ := by
      funext u
      exact congrArg ε (funext fun j => Fin.elim0 j)
    have pos : 0 < ε₀ := by
      unfold Region.Mem at hxs
      exact hxs.1 origin
    have mem : (mesh s.t s.x).conclusion ∈ scalarChecks s k b := by simp [scalarChecks]
    exact eq.symm ▸ h _ mem ε₀ pos⟩

theorem orders_of_pass {s : ScalarLayout P} {w : Tensor P} {k : Kind} {b : Bool}
    (h : ScalarPass s w k b) : s.ordersValid k b := by
  have mem : orderCheck s k b ∈ scalarChecks s k b := by simp [scalarChecks]
  have pass := h _ mem 1 zero_lt_one
  by_contra hn
  rw [orderCheck, ite_eq_right hn] at pass
  unfold Region.Mem at pass
  exact (lt_irrefl (0 : ℝ)) (pass.1 origin)

def packedCoef (t x : Axis) (v : Tensor (JetSpline.Data t x)) (i j : ℕ) : ℂ :=
  let a := t.cells+1+(x.cells+1)+2*(i*x.width+j)
  ⟨vectorEntry v a, vectorEntry v (a+1)⟩

private theorem coeffAt_eval (t x : Axis) (w : Slot Γ (JetSpline.Data t x)) (env : Tuple Tensor Γ)
    (i j : ℕ) (o : Coord []) : (coeffAt t x w i j).eval env o = packedCoef t x (env.get w) i j := by
  let a := t.cells+1+(x.cells+1)+2*(i*x.width+j)
  let part (u : Coord (JetSpline.Data t x).shape) (n : ℤ) : ℝ :=
    ((if ((u 0).val : ℤ) - n = 0 then 1 else 0 : ℤ) : ℝ) * env.get w u
  change (∑ u : Coord (JetSpline.Data t x).shape, (⟨part u a, part u ((a : ℤ)+1)⟩ : ℂ)) = _
  have hi : (a : ℤ)+1 = ((a+1 : ℕ) : ℤ) := by simp
  apply Complex.ext
  · simp only [Complex.re_sum, packedCoef]
    exact sum_delta_vector (env.get w) a
  · simp only [Complex.im_sum, packedCoef, hi]
    exact sum_delta_vector (env.get w) (a+1)

theorem decoded_coef (v : Tensor (JetSpline.Data t x)) (p q : Breakdown.CertCell.GivenShape.JetDof)
    (i j : ℕ) (hp : t.index p = some i) (hq : x.index q = some j) :
    (JetSpline.decode t x v).coef p q = packedCoef t x v i j := by
  simp [JetSpline.decode, packedCoef, hp, hq]

private theorem zeroCheck_eval (v : Tensor (JetSpline.Data t x)) (i j : ℕ) (ε : ℝ) :
    ((zeroCheck t x i j).residuals.eval (.cons v (test ε))).get .here origin =
      ε - ‖packedCoef t x v i j‖ := by
  let C := (coeffAt t x (.here : Slot [JetSpline.Data t x,R0] _ ) i j).eval (.cons v (test ε))
  change (∑ u : Coord [], ∑ _ : Coord [], (ε - Real.sqrt ((C u).re^2 + (C u).im^2))) = _
  have eval (u : Coord []) : C u = packedCoef t x v i j :=
    coeffAt_eval t x _ _ i j u
  simp [eval, Coord, Complex.norm_def, Complex.normSq_apply, pow_two]

private theorem constantCheck_eval (v : Tensor (JetSpline.Data t x)) (j : ℕ) (ε : ℝ) :
    ((constantCheck t x j).residuals.eval (.cons v (test ε))).get .here origin =
      ε - ‖packedCoef t x v 0 0 - packedCoef t x v 0 j‖ := by
  let C (b : ℕ) := (coeffAt t x (.here : Slot [JetSpline.Data t x,R0] _) 0 b).eval (.cons v (test ε))
  change (∑ u : Coord [], ∑ z : Coord [], ∑ _ : Coord [],
    (ε - Real.sqrt (((C 0 u-C j z).re)^2 + ((C 0 u-C j z).im)^2))) = _
  have eval (b : ℕ) (u : Coord []) : C b u = packedCoef t x v 0 b :=
    coeffAt_eval t x _ _ 0 b u
  simp [eval, Coord, Complex.norm_def, Complex.normSq_apply, pow_two]

theorem zero_of_check (v : Tensor (JetSpline.Data t x)) (i j : ℕ)
    (h : ∀ ε : ℝ, 0 < ε → (zeroCheck t x i j).Mem v (test ε)) :
    packedCoef t x v i j = 0 := by
  by_contra hn
  have hp := h _ (norm_pos_iff.mpr hn)
  unfold Region.Mem at hp
  have ho : 0 < ((zeroCheck t x i j).residuals.eval
      (.cons v (test ‖packedCoef t x v i j‖))).get .here origin :=
    hp.1 origin
  rw [zeroCheck_eval, sub_self] at ho
  exact (lt_irrefl (0 : ℝ)) ho

theorem constant_of_check (v : Tensor (JetSpline.Data t x)) (j : ℕ)
    (h : ∀ ε : ℝ, 0 < ε → (constantCheck t x j).Mem v (test ε)) :
    packedCoef t x v 0 0 = packedCoef t x v 0 j := by
  by_contra hn
  have hp := h _ (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
  unfold Region.Mem at hp
  have ho : 0 < ((constantCheck t x j).residuals.eval
      (.cons v (test ‖packedCoef t x v 0 0 - packedCoef t x v 0 j‖))).get .here origin :=
    hp.1 origin
  rw [constantCheck_eval, sub_self] at ho
  exact (lt_irrefl (0 : ℝ)) ho

end
end AlpogeBuckmaster.Translation.PotentialSeries
