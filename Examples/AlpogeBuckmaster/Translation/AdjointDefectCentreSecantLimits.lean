import Mathlib.Analysis.Calculus.Taylor
import Translation.DefectFields

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open Breakdown Breakdown.AdjointDefect Filter
open scoped ContDiff Topology
noncomputable section

def centralDifference (F : Space → Space) (y v : Space) (h : ℝ) : Space :=
  (h^2)⁻¹ • (F (y+h • v) - (2 : ℝ) • F y + F (y+(-h) • v))

def laplacianDifference (F : Space → Space) (y : Space) (h : ℝ) : Space :=
  ∑ i : Fin 3, centralDifference F y (unitVector i) h

private theorem central_taylor_limit (g : ℝ → Space) (hg : ContDiffAt ℝ 2 g 0) :
    Tendsto (fun h : ℝ => (h^2)⁻¹ • (g h - (2 : ℝ) • g 0 + g (-h)))
      (𝓝[>] (0 : ℝ)) (𝓝 (iteratedDeriv 2 g 0)) := by
  obtain ⟨u,hu,hgU⟩ := hg.contDiffOn le_rfl (by norm_num)
  obtain ⟨δ,δpos,hδ⟩ := Metric.mem_nhds_iff.mp hu
  let s := Metric.ball (0 : ℝ) δ
  have hs : s ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ δpos
  have hz : (0 : ℝ) ∈ s := Metric.mem_ball_self δpos
  have hgS : ContDiffOn ℝ 2 g s := hgU.mono hδ
  let T := taylorWithinEval g 2 s 0
  have lim : Tendsto (fun x : ℝ => (x^2)⁻¹ • (g x-T x)) (𝓝 (0 : ℝ)) (𝓝 (0 : Space)) := by
    have ht := taylor_tendsto (convex_ball (0 : ℝ) δ) hz hgS
    rw [nhdsWithin_eq_nhds.mpr hs] at ht
    simpa only [T, sub_zero] using ht
  have minus : Tendsto (fun h : ℝ => (h^2)⁻¹ • (g (-h)-T (-h))) (𝓝 (0 : ℝ)) (𝓝 (0 : Space)) := by
    have hn : Tendsto (fun h : ℝ => -h) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
    simpa only [Function.comp_def, neg_sq] using lim.comp hn
  have both := ((lim.add minus).add_const (iteratedDeriv 2 g 0)).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simp only [zero_add] at both
  refine both.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have pos : 0 < h := hh
  have Taylor (x : ℝ) : T x = g 0 + x • iteratedDeriv 1 g 0 +
      ((x^2)/2 : ℝ) • iteratedDeriv 2 g 0 := by
    unfold T
    norm_num [show (2 : ℕ) = 1+1 from rfl, show (1 : ℕ) = 0+1 from rfl,
      taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_of_isOpen Metric.isOpen_ball hz,
      derivWithin_of_mem_nhds hs, div_eq_mul_inv, mul_comm]
    rw [iteratedDerivWithin_of_isOpen (show IsOpen s from Metric.isOpen_ball) hz]
  rw [Taylor h, Taylor (-h), neg_sq]
  match_scalars <;> field_simp [pos.ne'] <;> ring

private theorem line_second_derivative (F : Space → Space) (y v : Space)
    (hf : ContDiffAt ℝ 2 F y) :
    iteratedDeriv 2 (fun h : ℝ => F (y+h • v)) 0 = secondDeriv F y v v := by
  let line (h : ℝ) := y+h • v
  have zero : line 0 = y := by simp [line]
  have hl (t : ℝ) : HasDerivAt line v t := by
    simpa only [line, one_smul, id_eq] using (((hasDerivAt_id t).smul_const v).const_add y)
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ F (line t) := by
    have lineLim : Tendsto line (𝓝 (0 : ℝ)) (𝓝 y) :=
      zero ▸ (hl 0).continuousAt.tendsto
    exact lineLim.eventually ((hf.eventually (by norm_num)).mono fun _ hf => hf.differentiableAt (by norm_num))
  have eq : (deriv (fun t => F (line t))) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => fderiv ℝ F (line t) v) := by
    filter_upwards [near] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
  change iteratedDeriv 2 (fun t => F (line t)) 0 = _
  rw [show (2 : ℕ) = 1+1 from rfl, iteratedDeriv_succ', iteratedDeriv_one, eq.deriv_eq]
  have hd := (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  let ev := ContinuousLinearMap.apply ℝ Space v
  have dG := ev.hasFDerivAt.comp y hd.hasFDerivAt
  rw [← zero] at dG
  have lap := (dG.comp_hasDerivAt (0 : ℝ) (hl 0)).deriv
  simpa [Function.comp_def, ev, zero, secondDeriv] using lap

/-- The centred stencil converges to the three diagonal entries of the
actual Fréchet Hessian when the field is twice continuously differentiable at y. -/
theorem laplacianDifference_tendsto (F : Space → Space) (y : Space) (hf : ContDiffAt ℝ 2 F y) :
    Tendsto (laplacianDifference F y) (𝓝[>] (0 : ℝ)) (𝓝 (secondDerivTrace (secondDeriv F y))) := by
  unfold laplacianDifference secondDerivTrace
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  let v := unitVector i
  have line : ContDiff ℝ 2 (fun h : ℝ => y+h • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have g : ContDiffAt ℝ 2 (fun h : ℝ => F (y+h • v)) 0 :=
    (show ContDiffAt ℝ 2 F (y+(0 : ℝ) • v) by simpa using hf).comp 0 line.contDiffAt
  have lim := central_taylor_limit (fun h : ℝ => F (y+h • v)) g
  rw [line_second_derivative F y v hf] at lim
  change Tendsto (fun h : ℝ => (h^2)⁻¹ • (F (y+h • v) - (2 : ℝ) • F y + F (y+(-h) • v))) _ _
  simpa only [zero_smul, add_zero] using lim

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
