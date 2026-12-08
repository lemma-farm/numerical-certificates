import PaperDefinitions

namespace AlpogeBuckmaster.Translation.VelocityProduct

open Breakdown Filter
open scoped ContDiff Topology
noncomputable section

structure Jet (α : Type*) where
  value : α
  firstV : α
  firstW : α
  mixed : α

namespace Jet

def mul {α : Type*} [NonUnitalNonAssocSemiring α] (a b : Jet α) : Jet α :=
  ⟨a.value * b.value,
    a.firstV * b.value + a.value * b.firstV,
    a.firstW * b.value + a.value * b.firstW,
    a.mixed * b.value + a.firstW * b.firstV + (a.firstV * b.firstW + a.value * b.mixed)⟩

def sum {α ι : Type*} [AddCommMonoid α] (s : Finset ι) (J : ι → Jet α) : Jet α :=
  ⟨∑ i ∈ s, (J i).value, ∑ i ∈ s, (J i).firstV,
    ∑ i ∈ s, (J i).firstW, ∑ i ∈ s, (J i).mixed⟩

def ofReal (a : Jet ℝ) : Jet ℂ :=
  ⟨a.value, a.firstV, a.firstW, a.mixed⟩

/-- The last coordinate differentiates first along w, then along v. -/
def atPoint {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (f : Space → α) (y v w : Space) : Jet α :=
  ⟨f y, fderiv ℝ f y v, fderiv ℝ f y w, fderiv ℝ (fun z => fderiv ℝ f z w) y v⟩

private theorem eventually_diff {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {f : Space → α} {y : Space} (h : ContDiffAt ℝ 2 f y) :
    ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
  (h.eventually (by norm_num)).mono fun _ hz => hz.differentiableAt (by norm_num)

private theorem diff_first {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {f : Space → α} {y : Space} (h : ContDiffAt ℝ 2 f y) (w : Space) :
    DifferentiableAt ℝ (fun z => fderiv ℝ f z w) y :=
  (ContinuousLinearMap.apply ℝ α w).differentiableAt.comp y
    ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))

private theorem mul_first {f g : Space → ℂ} {z : Space}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (v : Space) :
    fderiv ℝ (fun x => f x * g x) z v = fderiv ℝ f z v * g z + f z * fderiv ℝ g z v := by
  rw [fderiv_fun_mul' hf hg]
  change f z * fderiv ℝ g z v + fderiv ℝ f z v * g z = _
  exact add_comm _ _

theorem atPoint_mul {f g : Space → ℂ} {y : Space} (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) (v w : Space) :
    atPoint (fun z => f z * g z) y v w = (atPoint f y v w).mul (atPoint g y v w) := by
  have df := hf.differentiableAt (by norm_num)
  have dg := hg.differentiableAt (by norm_num)
  let f' x := fderiv ℝ f x w
  let g' x := fderiv ℝ g x w
  have heq : (fun x => fderiv ℝ (fun z => f z * g z) x w) =ᶠ[𝓝 y]
      fun x => f' x * g x + f x * g' x := by
    filter_upwards [eventually_diff hf, eventually_diff hg] with z dfz dgz using mul_first dfz dgz w
  have df' : DifferentiableAt ℝ f' y := diff_first hf w
  have dg' : DifferentiableAt ℝ g' y := diff_first hg w
  have mixed :
      fderiv ℝ (fun x => fderiv ℝ (fun z => f z * g z) x w) y v =
        fderiv ℝ f' y v * g y + f' y * fderiv ℝ g y v +
          (fderiv ℝ f y v * g' y + f y * fderiv ℝ g' y v) := by
    rw [heq.fderiv_eq]
    have da := fderiv_fun_add (f := fun x => f' x * g x) (g := fun x => f x * g' x)
      (df'.mul dg) (df.mul dg')
    rw [da]
    change fderiv ℝ (fun x => f' x * g x) y v +
      fderiv ℝ (fun x => f x * g' x) y v = _
    rw [mul_first df' dg, mul_first df dg']
  simp only [atPoint, mul, mul_first df dg, mixed, f', g']

theorem atPoint_sum {ι : Type*} (s : Finset ι) {f : ι → Space → ℂ} {y : Space}
    (smooth : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) y) (v w : Space) :
    atPoint (fun z => ∑ i ∈ s, f i z) y v w = sum s (fun i => atPoint (f i) y v w) := by
  have first : ∀ u, fderiv ℝ (fun z => ∑ i ∈ s, f i z) y u =
      ∑ i ∈ s, fderiv ℝ (f i) y u := by
    intro u
    rw [fderiv_fun_sum (fun i hi => (smooth i hi).differentiableAt (by norm_num)),
      sum_apply]
  have near : ∀ᶠ z in 𝓝 y, ∀ i ∈ s, DifferentiableAt ℝ (f i) z := by
    rw [Filter.eventually_all_finset s]
    exact fun i hi => eventually_diff (smooth i hi)
  have heq : (fun z => fderiv ℝ (fun x => ∑ i ∈ s, f i x) z w) =ᶠ[𝓝 y]
      fun z => ∑ i ∈ s, fderiv ℝ (f i) z w := by
    filter_upwards [near] with z hz
    rw [fderiv_fun_sum hz, sum_apply]
  have mixed :
      fderiv ℝ (fun z => fderiv ℝ (fun x => ∑ i ∈ s, f i x) z w) y v =
        ∑ i ∈ s, fderiv ℝ (fun z => fderiv ℝ (f i) z w) y v := by
    rw [heq.fderiv_eq, fderiv_fun_sum (fun i hi => diff_first (smooth i hi) w),
      sum_apply]
  simp only [atPoint, sum, first, mixed]

theorem atPoint_ofReal {f : Space → ℝ} {y : Space} (h : ContDiffAt ℝ 2 f y) (v w : Space) :
    atPoint (fun z => (f z : ℂ)) y v w = (atPoint f y v w).ofReal := by
  have first (z u : Space) (hz : DifferentiableAt ℝ f z) :
      fderiv ℝ (fun x => (f x : ℂ)) z u = (fderiv ℝ f z u : ℂ) := by
    rw [show (fun x => (f x : ℂ)) = Complex.ofRealCLM ∘ f from rfl,
      Complex.ofRealCLM.fderiv_comp_left hz]
    rfl
  have heq : (fun z => fderiv ℝ (fun x => (f x : ℂ)) z w) =ᶠ[𝓝 y]
      fun z => ((fderiv ℝ f z w : ℝ) : ℂ) :=
    (eventually_diff h).mono fun z hz => first z w hz
  have mixed : fderiv ℝ (fun z => fderiv ℝ (fun x => (f x : ℂ)) z w) y v =
      (fderiv ℝ (fun z => fderiv ℝ f z w) y v : ℂ) := by
    rw [heq.fderiv_eq]
    exact firstDerivative (diff_first h w)
  simp only [atPoint, ofReal, first _ _ (h.differentiableAt (by norm_num)), mixed]
where
  firstDerivative {g : Space → ℝ} (hg : DifferentiableAt ℝ g y) :
      fderiv ℝ (fun z => (g z : ℂ)) y v = (fderiv ℝ g y v : ℂ) := by
    rw [show (fun z => (g z : ℂ)) = Complex.ofRealCLM ∘ g from rfl,
      Complex.ofRealCLM.fderiv_comp_left hg]
    rfl

/-- Selecting a coordinate after the Cartesian derivatives agrees with
differentiating the actual function coordinate. -/
theorem atPoint_components (f : Space → Fin 3 → ℂ) {y : Space}
    (h : ContDiffAt ℝ 2 f y) (v w : Space) (i : Fin 3) :
    atPoint (fun z => f z i) y v w =
      ⟨f y i, fderiv ℝ f y v i, fderiv ℝ f y w i,
        fderiv ℝ (fun z => fderiv ℝ f z) y v w i⟩ := by
  let π := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) i
  have first (z u : Space) (hz : DifferentiableAt ℝ f z) :
      fderiv ℝ (fun x => f x i) z u = fderiv ℝ f z u i := by
    rw [show (fun x => f x i) = π ∘ f from rfl, π.fderiv_comp_left hz]
    rfl
  have heq : (fun z => fderiv ℝ (fun x => f x i) z w) =ᶠ[𝓝 y]
      fun z => fderiv ℝ f z w i := (eventually_diff h).mono fun z hz => first z w hz
  let m := π.comp (ContinuousLinearMap.apply ℝ (Fin 3 → ℂ) w)
  have mixed : fderiv ℝ (fun z => fderiv ℝ (fun x => f x i) z w) y v =
      fderiv ℝ (fun z => fderiv ℝ f z) y v w i := by
    rw [heq.fderiv_eq, show (fun z => fderiv ℝ f z w i) = m ∘ fderiv ℝ f from rfl,
      m.fderiv_comp_left ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))]
    rfl
  simp only [atPoint, first _ _ (h.differentiableAt (by norm_num)), mixed]

end Jet

end
end AlpogeBuckmaster.Translation.VelocityProduct
