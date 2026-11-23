import PaperDefinitions

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open Breakdown Filter
open scoped ContDiff Topology
noncomputable section

private def line (y v : Space) (t : ℝ) : Space := y + t • v

private theorem line_deriv (y v : Space) : HasDerivAt (line y v) v 0 := by
  change HasDerivAt (fun a : ℝ => y + a • v) v 0
  simpa only [id_eq,one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y)

private theorem line_zero (y v : Space) : line y v 0 = y := by simp [line]

/-- Arithmetic values and the two directional jets used by the weight field
program, with the first direction in the inner derivative. -/
structure ScalarJet where
  value : Space → ℝ
  first : Space → Space → ℝ
  second : Space → Space → Space → ℝ

structure ScalarJet.Sound (J : ScalarJet) (U : Set Space) : Prop where
  smooth : ∀ y ∈ U, ContDiffAt ℝ 2 J.value y
  first : ∀ y ∈ U, ∀ u, HasDerivAt (fun t => J.value (line y u t)) (J.first y u) 0
  second : ∀ y ∈ U, ∀ u v, HasDerivAt (fun t => J.first (line y v t) u) (J.second y u v) 0

theorem ScalarJet.Sound.fderiv {J : ScalarJet} {U : Set Space} (h : J.Sound U)
    {y : Space} (hy : y ∈ U) (u : Space) :
    fderiv ℝ J.value y u = J.first y u := by
  have d := (h.smooth y hy).differentiableAt (by norm_num)
  exact (d.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_deriv y u) (line_zero y u).symm).unique (h.first y hy u)

theorem ScalarJet.Sound.iteratedFDeriv {J : ScalarJet} {U : Set Space} (h : J.Sound U)
    (openU : IsOpen U) {y : Space} (hy : y ∈ U) (u v : Space) :
    iteratedFDeriv ℝ 2 J.value y ![v,u] = J.second y u v := by
  have sm := h.smooth y hy
  have it := sm.differentiableAt_iteratedFDeriv (m := 1) (by norm_num)
  rw [it.iteratedFDeriv_succ_apply_left']
  have germ : (fun z => _root_.fderiv ℝ J.value z u) =ᶠ[𝓝 y] fun z => J.first z u := by
    filter_upwards [openU.mem_nhds hy] with z hz
    exact h.fderiv hz u
  have eval_tail (z : Space) : _root_.iteratedFDeriv ℝ 1 J.value z (Fin.tail ![v,u]) =
      _root_.fderiv ℝ J.value z u := by rw [iteratedFDeriv_one_apply]; rfl
  simp only [eval_tail,Matrix.cons_val_zero]
  rw [germ.fderiv_eq]
  have d : DifferentiableAt ℝ (fun z => J.first z u) y :=
    ((sm.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply (differentiableAt_const u)
      |>.congr_of_eventuallyEq germ.symm
  exact (d.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_deriv y v) (line_zero y v).symm).unique
    (h.second y hy u v)

namespace ScalarJet

def constant (x : ℝ) : ScalarJet := ⟨fun _ => x, fun _ _ => 0, fun _ _ _ => 0⟩

theorem constant_sound (x : ℝ) (U : Set Space) : (constant x).Sound U :=
  ⟨fun _ _ => contDiffAt_const,fun _ _ _ => hasDerivAt_const _ _,fun _ _ _ _ => hasDerivAt_const _ _⟩

def coordinate (i : Fin 3) : ScalarJet := ⟨fun y => y i, fun _ u => u i, fun _ _ _ => 0⟩

theorem coordinate_sound (i : Fin 3) (U : Set Space) : (coordinate i).Sound U := by
  refine ⟨fun y _ => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.contDiffAt,?_,?_⟩
  · intro y _ u
    exact (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 (line_deriv y u)
  · intro y _ u v
    exact hasDerivAt_const _ _

def add (A B : ScalarJet) : ScalarJet :=
  ⟨fun y => A.value y+B.value y,
    fun y u => A.first y u+B.first y u,
    fun y u v => A.second y u v+B.second y u v⟩

theorem add_sound {A B : ScalarJet} {U : Set Space} (a : A.Sound U) (b : B.Sound U) :
    (A.add B).Sound U :=
  ⟨fun y hy => (a.smooth y hy).add (b.smooth y hy),
    fun y hy u => (a.first y hy u).add (b.first y hy u),
    fun y hy u v => (a.second y hy u v).add (b.second y hy u v)⟩

def mul (A B : ScalarJet) : ScalarJet :=
  ⟨fun y => A.value y*B.value y,
    fun y u => A.first y u*B.value y+A.value y*B.first y u,
    fun y u v => A.second y u v*B.value y + A.first y u*B.first y v +
      (A.first y v*B.first y u + A.value y*B.second y u v)⟩

theorem mul_sound {A B : ScalarJet} {U : Set Space} (a : A.Sound U) (b : B.Sound U) :
    (A.mul B).Sound U := by
  refine ⟨fun y hy => (a.smooth y hy).mul (b.smooth y hy), ?_, ?_⟩
  · intro y hy u
    simpa only [mul,line_zero] using (a.first y hy u).fun_mul (b.first y hy u)
  · intro y hy u v
    simpa only [mul,line_zero] using
      ((a.second y hy u v).fun_mul (b.first y hy v)).fun_add ((a.first y hy v).fun_mul (b.second y hy u v))

def pow (A : ScalarJet) : ℕ → ScalarJet
  | 0 => constant 1
  | n+1 => (A.pow n).mul A

theorem pow_sound {A : ScalarJet} {U : Set Space} (a : A.Sound U) (n : ℕ) :
    (A.pow n).Sound U := by
  induction n with
  | zero => exact constant_sound 1 _
  | succ n ih => exact mul_sound ih a

@[simp] theorem pow_value (A : ScalarJet) (n : ℕ) (y : Space) :
    (A.pow n).value y = A.value y ^ n := by
  induction n with
  | zero => simp [pow, constant]
  | succ n ih => simp [pow, mul, ih, pow_succ]

def sum (I : Finset α) (f : α → ScalarJet) : ScalarJet :=
  ⟨fun y => ∑ i ∈ I, (f i).value y,
   fun y u => ∑ i ∈ I, (f i).first y u,
   fun y u v => ∑ i ∈ I, (f i).second y u v⟩

theorem sum_sound {I : Finset α} {f : α → ScalarJet} {U : Set Space}
    (sound : ∀ i ∈ I, (f i).Sound U) : (sum I f).Sound U :=
  ⟨fun y hy => ContDiffAt.sum fun i hi => (sound i hi).smooth y hy,
   fun y hy u => HasDerivAt.fun_sum fun i hi => (sound i hi).first y hy u,
   fun y hy u v => HasDerivAt.fun_sum fun i hi => (sound i hi).second y hy u v⟩

def inv (A : ScalarJet) : ScalarJet :=
  ⟨fun y => (A.value y)⁻¹,
   fun y u => -A.first y u/(A.value y)^2,
   fun y u v => 2*A.first y u*A.first y v/(A.value y)^3-A.second y u v/(A.value y)^2⟩

theorem inv_sound {A : ScalarJet} {U : Set Space} (a : A.Sound U)
    (nz : ∀ y ∈ U, A.value y ≠ 0) : A.inv.Sound U := by
  refine ⟨fun y hy => (a.smooth y hy).inv (nz y hy), ?_, ?_⟩
  · intro y hy u
    simpa only [inv,line_zero] using (a.first y hy u).fun_inv (by simpa only [line_zero] using nz y hy)
  · intro y hy u v
    have out := (a.second y hy u v).neg.fun_div ((a.first y hy v).fun_pow 2)
      (by simpa only [line_zero] using pow_ne_zero 2 (nz y hy))
    change HasDerivAt (fun t => -A.first (line y v t) u / (A.value (line y v t))^2)
      (2*A.first y u*A.first y v/(A.value y)^3-A.second y u v/(A.value y)^2) 0
    convert out using 1
    simp only [line_zero,Pi.neg_apply]
    field_simp [nz y hy]
    ring

def sqrt (A : ScalarJet) : ScalarJet :=
  ⟨fun y => Real.sqrt (A.value y),
   fun y u => A.first y u/(2*Real.sqrt (A.value y)),
   fun y u v => A.second y u v/(2*Real.sqrt (A.value y)) -
      A.first y u*A.first y v/(4*(Real.sqrt (A.value y))^3)⟩

theorem sqrt_sound {A : ScalarJet} {U : Set Space} (a : A.Sound U)
    (positive : ∀ y ∈ U, 0 < A.value y) : A.sqrt.Sound U := by
  refine ⟨fun y hy => (a.smooth y hy).sqrt (positive y hy).ne', ?_, ?_⟩
  · intro y hy u
    simpa only [sqrt,line_zero] using (a.first y hy u).sqrt
      (by simpa only [line_zero] using (positive y hy).ne')
  · intro y hy u v
    have h := ((a.first y hy v).sqrt (by simpa only [line_zero] using (positive y hy).ne')).const_mul 2
    have nz := (Real.sqrt_pos.2 (positive y hy)).ne'
    have out := (a.second y hy u v).fun_div h (by simpa only [line_zero] using mul_ne_zero two_ne_zero nz)
    change HasDerivAt (fun t => A.first (line y v t) u / (2*Real.sqrt (A.value (line y v t))))
      (A.second y u v/(2*Real.sqrt (A.value y)) -
        A.first y u*A.first y v/(4*(Real.sqrt (A.value y))^3)) 0
    convert out using 1
    simp only [line_zero]
    field_simp [nz]
    ring

end ScalarJet

end
end AlpogeBuckmaster.Translation.WeightEnclosure
