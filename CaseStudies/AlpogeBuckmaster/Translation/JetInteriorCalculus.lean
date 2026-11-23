import Translation.JetInterior
import Translation.FirstJetDerivatives

namespace AlpogeBuckmaster.Translation.JetSpline
open NumericalCertificates RealNode Breakdown.CertCell.GivenShape Polynomial Filter
open Breakdown.CellCert.GivenFields (cellIndex tDeriv xDeriv)
open scoped Topology
noncomputable section

theorem cellIndex_locally_eq (bs : List ℝ) (z : ℝ) (away : z ∉ bs) :
    ∀ᶠ u in 𝓝 z, cellIndex bs u = cellIndex bs z := by
  have flags (ls : List ℝ) (miss : z ∉ ls) :
      ∀ᶠ u in 𝓝 z, ∀ b ∈ ls, decide (b ≤ u) = decide (b ≤ z) := by
    induction ls with
    | nil => simp
    | cons b ls ih =>
      have split : z ≠ b ∧ z ∉ ls := by simpa using miss
      have tail := ih split.2
      rcases lt_or_gt_of_ne split.1 with lt | gt
      · filter_upwards [Iio_mem_nhds lt, tail] with u hu rest c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · simp [(show u < c from hu).not_ge, lt.not_ge]
        · exact rest c hc
      · filter_upwards [Ioi_mem_nhds gt, tail] with u hu rest c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · simp [(show c < u from hu).le, gt.le]
        · exact rest c hc
  let ls := (bs.drop 1).dropLast
  have subset : ls ⊆ bs :=
    ((List.dropLast_sublist _).trans (List.drop_sublist _ _)).subset
  filter_upwards [flags ls (fun h => away (subset h))] with u h
  unfold cellIndex
  exact congrArg List.length (List.filter_congr h)

/-- The selected mixed partial of a decoded chart spline at a physical query. -/
def mixedTrace (H : Breakdown.CertCell.GivenShape.JetSpline) (a b : ℕ) (u v : ℝ) : ℂ :=
  MvPolynomial.eval ![(u : ℂ),(v : ℂ)] (xDeriv b (tDeriv a
    (H.toSpline.piece (cellIndex H.tAxis.breaks u) (cellIndex H.xAxis.breaks v))))

private theorem traceAlong (H : Breakdown.CertCell.GivenShape.JetSpline) (i j a b : ℕ)
    {p q : ℝ → ℝ} {τ dp dq : ℝ} (hp : HasDerivAt p dp τ) (hq : HasDerivAt q dq τ) :
    HasDerivAt (fun s => MvPolynomial.eval ![(p s : ℂ),(q s : ℂ)]
      (xDeriv b (tDeriv a (H.toSpline.piece i j))))
      ((dp : ℂ) * MvPolynomial.eval ![(p τ : ℂ),(q τ : ℂ)]
        (xDeriv b (tDeriv (a+1) (H.toSpline.piece i j))) +
      (dq : ℂ) * MvPolynomial.eval ![(p τ : ℂ),(q τ : ℂ)]
        (xDeriv (b+1) (tDeriv a (H.toSpline.piece i j)))) τ := by
  let T (k : ℕ) (d : JetDof) := derivative^[k] (H.tAxis.dofPoly i d)
  let X (k : ℕ) (e : JetDof) := derivative^[k] (H.xAxis.dofPoly j e)
  have Pt (d : JetDof) : HasDerivAt (fun s => (T a d).eval (p s : ℂ))
      ((dp : ℂ)*(T (a+1) d).eval (p τ : ℂ)) τ := by
    have h := ((T a d).hasDerivAt (p τ : ℂ)).comp_ofReal.hasFDerivAt.comp_hasDerivAt τ hp
    simpa only [T, Function.iterate_succ_apply', ContinuousLinearMap.smulRight_apply, one_apply_eq_self, Complex.real_smul] using! h
  have Qx (e : JetDof) : HasDerivAt (fun s => (X b e).eval (q s : ℂ))
      ((dq : ℂ)*(X (b+1) e).eval (q τ : ℂ)) τ := by
    have h := ((X b e).hasDerivAt (q τ : ℂ)).comp_ofReal.hasFDerivAt.comp_hasDerivAt τ hq
    simpa only [X, Function.iterate_succ_apply', ContinuousLinearMap.smulRight_apply, one_apply_eq_self, Complex.real_smul] using! h
  simp_rw [piece_mixed_eval]
  have each (d e : JetDof) : HasDerivAt
      (fun s => H.coef d e * (T a d).eval (p s : ℂ) * (X b e).eval (q s : ℂ))
      ((dp : ℂ)*(H.coef d e*(T (a+1) d).eval (p τ : ℂ)*(X b e).eval (q τ : ℂ)) +
        (dq : ℂ)*(H.coef d e*(T a d).eval (p τ : ℂ)*(X (b+1) e).eval (q τ : ℂ))) τ := by
    convert ((Pt d).const_mul (H.coef d e)).mul (Qx e) using 1
    ring
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun d _ => HasDerivAt.fun_sum fun e _ => each d e

/-- Differentiating a trace along an arbitrary differentiable chart curve only
advances the two polynomial derivative orders. The cell choice is locally fixed. -/
theorem mixedTrace_hasDerivAt (H : Breakdown.CertCell.GivenShape.JetSpline) (a b : ℕ)
    {p q : ℝ → ℝ} {τ dp dq : ℝ} (hp : HasDerivAt p dp τ) (hq : HasDerivAt q dq τ)
    (ap : p τ ∉ H.tAxis.breaks) (aq : q τ ∉ H.xAxis.breaks) :
    HasDerivAt (fun s => mixedTrace H a b (p s) (q s))
      ((dp : ℂ) * mixedTrace H (a+1) b (p τ) (q τ) +
        (dq : ℂ) * mixedTrace H a (b+1) (p τ) (q τ)) τ := by
  let i := cellIndex H.tAxis.breaks (p τ)
  let j := cellIndex H.xAxis.breaks (q τ)
  apply (traceAlong H i j a b hp hq).congr_of_eventuallyEq
  filter_upwards [hp.continuousAt.tendsto.eventually (cellIndex_locally_eq _ _ ap),
    hq.continuousAt.tendsto.eventually (cellIndex_locally_eq _ _ aq)] with s hs ht
  simp only [mixedTrace,hs,ht,i,j]

/-- The actual selected chart spline is the zero-order trace. -/
theorem mixedTrace_zero (H : Breakdown.CertCell.GivenShape.JetSpline) (u v : ℝ) :
    mixedTrace H 0 0 u v = H.toSpline.evalHalf u v := rfl

end
end AlpogeBuckmaster.Translation.JetSpline
