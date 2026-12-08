import Translation.ReducedJetSources
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

namespace AlpogeBuckmaster.Translation.ReducedJet
open Breakdown Breakdown.CertCell.GivenShape Polynomial Filter
open scoped Topology
noncomputable section

theorem Formula.contDiffAt_value (f : Formula) (v : Space → AtomValues) (y : Space)
    (n : WithTop ℕ∞) (h : ∀ s a b, (s,a,b) ∈ f.atoms →
      ContDiffAt ℝ n (fun z => v z s a b) y) :
    ContDiffAt ℝ n (fun z => f.value (v z)) y := by
  induction f with
  | integer _ | imaginary _ => exact contDiffAt_const
  | source s a b => exact h s a b (by simp [Formula.atoms])
  | neg u hu => exact (hu h).neg
  | add u w hu hw =>
    exact (hu (fun s a b e => h s a b (List.mem_append_left _ e))).add
      (hw (fun s a b e => h s a b (List.mem_append_right _ e)))
  | mul u w hu hw =>
    exact (hu (fun s a b e => h s a b (List.mem_append_left _ e))).mul
      (hw (fun s a b e => h s a b (List.mem_append_right _ e)))
  | pow u m hu => exact (hu h).pow m

set_option maxHeartbeats 450000 in
theorem mixedTrace_contDiffAt (H : JetSpline) (a b : ℕ) {t x : Space → ℝ} (y : Space)
    (n : WithTop ℕ∞) (rt : ContDiffAt ℝ n t y) (rx : ContDiffAt ℝ n x y)
    (ht : t y ∉ H.tAxis.breaks) (hx : x y ∉ H.xAxis.breaks) :
    ContDiffAt ℝ n (fun z => JetSpline.mixedTrace H a b (t z) (x z)) y := by
  let i := Breakdown.CellCert.GivenFields.cellIndex H.tAxis.breaks (t y)
  let j := Breakdown.CellCert.GivenFields.cellIndex H.xAxis.breaks (x y)
  have eval (c : Polynomial ℂ) {p : Space → ℝ} (hp : ContDiffAt ℝ n p y) :
      ContDiffAt ℝ n (fun u => c.eval (p u : ℂ)) y := by
    have hpc : ContDiff ℝ n (fun u : ℂ => c.eval u) := by
      induction c using Polynomial.induction_on' with
      | add p q hp hq => simpa only [Polynomial.eval_add] using! hp.add hq
      | monomial k z =>
        simpa only [Polynomial.eval_monomial] using! (contDiff_const (c:=z)).mul (contDiff_id.pow k)
    exact hpc.contDiffAt.comp y (Complex.ofRealCLM.contDiff.contDiffAt.comp y hp)
  let T (d : JetDof) := derivative^[a] (H.tAxis.dofPoly i d)
  let X (e : JetDof) := derivative^[b] (H.xAxis.dofPoly j e)
  have smooth : ContDiffAt ℝ n (fun z => ∑ d ∈ H.tAxis.dofs, ∑ e ∈ H.xAxis.dofs,
      H.coef d e * (T d).eval (t z : ℂ) * (X e).eval (x z : ℂ)) y := by
    apply ContDiffAt.sum
    intro d _
    apply ContDiffAt.sum
    intro e _
    exact (contDiffAt_const.mul (eval (T d) rt)).mul (eval (X e) rx)
  apply smooth.congr_of_eventuallyEq
  filter_upwards [rt.continuousAt.tendsto.eventually (JetSpline.cellIndex_locally_eq _ _ ht),
    rx.continuousAt.tendsto.eventually (JetSpline.cellIndex_locally_eq _ _ hx)] with u hu hv
  simp only [JetSpline.mixedTrace, hu, hv, JetSpline.piece_mixed_eval, T, X, i, j]

theorem originTrace_contDiffAt (g : OriginProfile) (a : ℕ) {t : Space → ℝ} (y : Space)
    (n : WithTop ℕ∞) (rt : ContDiffAt ℝ n t y) (apart : t y ≠ g.edge) :
    ContDiffAt ℝ n (fun z => originTrace g a (t z)) y := by
  rcases lt_or_gt_of_ne apart with lt | gt
  · have pol := ((derivative^[a] g.poly).contDiff_aeval n).contDiffAt.comp y rt
    apply pol.congr_of_eventuallyEq
    filter_upwards [rt.continuousAt.tendsto.eventually (Iio_mem_nhds lt)] with z hz
    simp [originTrace, (show t z < g.edge from hz).le, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  · refine (contDiffAt_const (c := if a=0 then g.tail else 0)).congr_of_eventuallyEq ?_
    filter_upwards [rt.continuousAt.tendsto.eventually (Ioi_mem_nhds gt)] with z hz
    simp [originTrace, (show g.edge < t z from hz).not_ge]

theorem decoded_contDiffAt (H K : JetSpline) (g : OriginProfile) (a : ℂ) (slope : ℕ → ℝ → ℝ)
    {t x : Space → ℝ} (y : Space) (n : WithTop ℕ∞) (rt : ContDiffAt ℝ n t y) (rx : ContDiffAt ℝ n x y)
    (smooth : SmoothChart H K g (t y) (x y)) (f : Formula)
    (dslope : ∀ i, (Source.slope,i,0) ∈ f.atoms → ContDiffAt ℝ n (slope i) (t y)) :
    ContDiffAt ℝ n (fun z => f.value (decodedInputs H K g a slope (t z) (x z))) y := by
  apply f.contDiffAt_value
  intro s i j hs
  have real {p : Space → ℝ} (h : ContDiffAt ℝ n p y) :
      ContDiffAt ℝ n (fun z => (p z : ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y h
  cases s with
  | radialCoordinate =>
    rcases i with _ | _ | i <;> cases j <;> first | exact real rt | exact contDiffAt_const
  | heightCoordinate =>
    cases i <;> rcases j with _ | _ | j <;> first | exact real rx | exact contDiffAt_const
  | axisCoefficient =>
    cases i <;> cases j <;> exact contDiffAt_const
  | primary => exact mixedTrace_contDiffAt H i j y n rt rx smooth.primary_t smooth.primary_x
  | secondary => exact mixedTrace_contDiffAt K i j y n rt rx smooth.secondary_t smooth.secondary_x
  | slope =>
    cases j with
    | zero => exact real ((dslope i hs).comp y rt)
    | succ j => exact contDiffAt_const
  | origin =>
    cases j with
    | zero => exact real (originTrace_contDiffAt g i y n rt smooth.origin)
    | succ j => exact contDiffAt_const

private theorem eventually_avoids {f : Space → ℝ} {y : Space} (hf : ContinuousAt f y) (ks : List ℝ)
    (hk : f y ∉ ks) : ∀ᶠ z in 𝓝 y, f z ∉ ks := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have e : f y ≠ k ∧ f y ∉ ks := by simpa using hk
    have mem : {r : ℝ | r ≠ k} ∈ 𝓝 (f y) := isClosed_singleton.isOpen_compl.mem_nhds e.1
    filter_upwards [hf.tendsto.eventually mem, ih e.2] with z hz hz'
    exact fun bad => (List.mem_cons.mp bad).elim hz hz'

theorem SmoothChart.eventuallyAt {H K : JetSpline} {g : OriginProfile} {t x : Space → ℝ} {y : Space}
    (h : SmoothChart H K g (t y) (x y)) (t' : ContinuousAt t y) (x' : ContinuousAt x y) :
    ∀ᶠ z in 𝓝 y, SmoothChart H K g (t z) (x z) := by
  have e : t y ∉ [g.edge] := by simpa using h.origin
  filter_upwards [eventually_avoids t' _ h.primary_t, eventually_avoids x' _ h.primary_x,
    eventually_avoids t' _ h.secondary_t, eventually_avoids x' _ h.secondary_x,
    eventually_avoids t' _ e] with z a b c d e
  exact ⟨a,b,c,d,by simpa using e⟩

end
end AlpogeBuckmaster.Translation.ReducedJet
